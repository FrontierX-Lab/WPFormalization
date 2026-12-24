import Papers.WP.Proof.AlgebraicGeometry.ActualLaurentCechResidueDual
import Papers.WP.Proof.AlgebraicGeometry.ActualFreeLaurentTransitionFiniteProjective

/-! The coordinate residue functional is the residue of evaluation by
a genuine Laurent-linear functional on the free overlap module. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Finsupp LaurentPolynomial

namespace WP.AlgebraicGeometry

variable {R J : Type} [CommRing R]

local notation "L" => (LaurentPolynomial R)
local notation "E" => (J →₀ L)
local notation "A" => (J × ℤ →₀ R)

/-- The original Laurent-linear evaluation with the given finite
Laurent coefficient vector. -/
def actualFreeLaurentFunctional (a : A) : E →ₗ[L] L :=
  Finsupp.lsum L (fun j => ((actualFreeLaurentCoefficients (J := J)).symm a j) • LinearMap.id)

@[simp] theorem actualFreeLaurentFunctional_single (a : A) (j : J) (v : L) :
    actualFreeLaurentFunctional a (single j v) = (actualFreeLaurentCoefficients.symm a j) * v := by
  rw [actualFreeLaurentFunctional, Finsupp.lsum_single]
  rfl

private theorem coeff_single (j : J) (r : R) (k : ℤ) :
    actualFreeLaurentCoefficients (single j (LaurentPolynomial.C r * T k)) =
      single (j, k) r := by
  classical
  ext ⟨i,m⟩
  change (single j (LaurentPolynomial.C r * T k) i).coeff m = _
  by_cases h : j = i
  · subst i
    rw [Finsupp.single_eq_same, ← LaurentPolynomial.single_eq_C, LaurentPolynomial.T,
      AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
    change single k r m = single (j,k) r (j,m)
    simp only [Finsupp.single_apply, Prod.mk.injEq, true_and]
  · simp [h]

private theorem coeff_C_mul_T (a : L) (r : R) (k : ℤ) :
    (a * (LaurentPolynomial.C r * T k)).coeff (-1) = a.coeff (-1 - k) * r := by
  have h : a * (LaurentPolynomial.C r * T k) = (T k * a) * LaurentPolynomial.C r := by
    ring
  rw [h]
  have he : (T k * a) * LaurentPolynomial.C r = r • (T k * a) := by
    rw [Algebra.smul_def, ← LaurentPolynomial.C_eq_algebraMap, mul_comm]
  rw [he]
  change r * (T k * a).coeff (-1) = _
  rw [mul_comm r, ← WP.AlgebraicGeometry.ProjectiveH1.actualLaurentResiduePairing_T a k]
  congr 1
  change (T k * a).coeff (-1) = (a * T k).coeff (-1)
  rw [mul_comm]

/-- The two true residue functionals agree on every Laurent coefficient
vector, through the original overlap coordinate equivalence. -/
theorem actualFreeLaurentFunctional_residue (a : A) (x : E) :
    (actualFreeLaurentFunctional a x).coeff (-1) =
      actualLaurentCoordinateResidue a (actualFreeLaurentCoefficients x) := by
  let r : L →ₗ[R] R := (Finsupp.lapply (-1)).comp
    (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap
  let φ := r.comp ((actualFreeLaurentFunctional a).restrictScalars R)
  let ψ := (actualLaurentCoordinateResidue a).comp
    (actualFreeLaurentCoefficients (R := R) (J := J)).toLinearMap
  change φ x = ψ x
  suffices h : φ = ψ from DFunLike.congr_fun h x
  apply Finsupp.lhom_ext
  intro j v
  induction v using LaurentPolynomial.induction_on' with
  | add u w hu hw =>
    rw [Finsupp.single_add, map_add, map_add, hu, hw]
  | C_mul_T k r =>
    change (actualFreeLaurentFunctional a (single j (LaurentPolynomial.C r * T k))).coeff (-1) =
      actualLaurentCoordinateResidue a (actualFreeLaurentCoefficients
        (single j (LaurentPolynomial.C r * T k)))
    rw [actualFreeLaurentFunctional_single, coeff_C_mul_T, coeff_single,
      actualLaurentCoordinateResidue_single]
    congr 1

/-- The literal overlap coefficients of a Laurent-linear functional are
uniquely determined by its evaluations on the genuine free basis. -/
theorem actualFreeLaurentFunctional_injective :
    Function.Injective (actualFreeLaurentFunctional (R := R) (J := J)) := by
  intro a b h
  apply (actualFreeLaurentCoefficients (R := R) (J := J)).symm.injective
  apply Finsupp.ext
  intro j
  have he := DFunLike.congr_fun h (single j (1 : L))
  simpa only [actualFreeLaurentFunctional_single, mul_one] using he

/-- A Laurent-linear functional on the actual finite free overlap module
is obtained by evaluation against its genuine Laurent coefficient vector. -/
theorem actualFreeLaurentFunctional_surjective [Finite J] :
    Function.Surjective (actualFreeLaurentFunctional (R := R) (J := J)) := by
  classical
  let := Fintype.ofFinite J
  intro f
  let b : E := Finsupp.equivFunOnFinite.symm fun j => f (single j 1)
  let a := (actualFreeLaurentCoefficients (R := R) (J := J)) b
  use a
  apply Finsupp.lhom_ext
  intro j v
  rw [actualFreeLaurentFunctional_single, LinearEquiv.symm_apply_apply]
  change f (single j 1) * v = f (single j v)
  rw [mul_comm, ← smul_eq_mul, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]

end WP.AlgebraicGeometry
