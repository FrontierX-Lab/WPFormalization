import Papers.WP.Proof.Geometry.Node.NonzeroProjectiveLineIso
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Etale.Kaehler

/-! The canonical differential transition of the two original line
charts on their genuine common Laurent overlap. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Polynomial LaurentPolynomial KaehlerDifferential TensorProduct
open scoped TensorProduct
open WP.Geometry.NonzeroProjectiveLine

namespace WP.AlgebraicGeometry.ProjectiveH1

variable (K : Type) [Field K]

private abbrev L := LaurentPolynomial K

private instance projectiveLineLaurentCotangentTower : IsScalarTower K (Polynomial K) (L K) :=
  IsScalarTower.of_algebraMap_eq fun k => by
    change LaurentPolynomial.C k = Polynomial.toLaurent (Polynomial.C k)
    exact (Polynomial.toLaurent_C _).symm

/-- The actual original Laurent overlap has its Kähler line framed by
the genuine derivative of its Laurent coordinate. -/
def actualProjectiveLineLaurentCotangentFrame : Ω[L K⁄K] ≃ₗ[L K] L K := by
  let : Algebra.FormallyEtale (Polynomial K) (L K) :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers (X : Polynomial K))
  exact (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K (Polynomial K) (L K)).symm.trans
    ((TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl (L K) (L K))
      (KaehlerDifferential.polynomialEquiv K)).trans
      (TensorProduct.AlgebraTensorModule.rid (Polynomial K) (L K) (L K)))

/-- The original overlap frame sends its coordinate differential to one. -/
theorem actualProjectiveLineLaurentCotangentFrame_coordinate :
    actualProjectiveLineLaurentCotangentFrame K (D K (L K) (T 1)) = 1 := by
  let : Algebra.FormallyEtale (Polynomial K) (L K) :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers (X : Polynomial K))
  unfold actualProjectiveLineLaurentCotangentFrame
  rw [← Polynomial.toLaurent_X]
  change (TensorProduct.AlgebraTensorModule.rid (Polynomial K) (L K) (L K))
    ((TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl (L K) (L K))
      (KaehlerDifferential.polynomialEquiv K))
      ((KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K (Polynomial K) (L K)).symm
        (D K (L K) (algebraMap (Polynomial K) (L K) X)))) = 1
  rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    TensorProduct.AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply,
    TensorProduct.AlgebraTensorModule.rid_tmul]
  have h : KaehlerDifferential.polynomialEquiv K (D K (Polynomial K) X) = 1 := by
    rw [← (KaehlerDifferential.polynomialEquiv K).apply_symm_apply 1,
      KaehlerDifferential.polynomialEquiv_symm, one_smul]
  rw [h, one_smul]

/-- The inverse coordinate has its actual derivative in the common
Laurent overlap with the original orientation sign. -/
theorem actualProjectiveLineLaurentCotangent_inverse :
    D K (L K) (T (-1)) = -((T (-2) : L K) • D K (L K) (T 1)) := by
  let δ := D K (L K)
  have h : (T 1 : L K) • δ (T (-1)) + (T (-1) : L K) • δ (T 1) = 0 := by
    rw [← Derivation.leibniz, ← LaurentPolynomial.T_add, show (1 : ℤ) + (-1) = 0 by decide,
      LaurentPolynomial.T_zero, Derivation.map_one_eq_zero]
  have h' := eq_neg_of_add_eq_zero_left h
  change δ (T (-1)) = -((T (-2) : L K) • δ (T 1))
  calc
    _ = (T (-1) : L K) • ((T 1 : L K) • δ (T (-1))) := by
      rw [smul_smul, ← LaurentPolynomial.T_add, show (-1 : ℤ) + 1 = 0 by decide,
        LaurentPolynomial.T_zero, one_smul]
    _ = _ := by
      rw [h', smul_neg, smul_smul, ← LaurentPolynomial.T_add,
        show (-1 : ℤ) + (-1) = -2 by decide]

/-- The two literal projective-line coordinate differentials restrict
to the common Laurent frame with coefficients one and minus t⁻². -/
theorem actualProjectiveLineLaurentCotangentFrame_restrict (i : Bool) :
    actualProjectiveLineLaurentCotangentFrame K
      (D K (L K) (lineLaurentPolynomial K i (Polynomial.X : K[X]))) =
      (if i then 1 else -(T (-2) : L K)) := by
  cases i
  · rw [show lineLaurentPolynomial K false (Polynomial.X : K[X]) = (T (-1) : L K) by
        simp [lineLaurentPolynomial],
      actualProjectiveLineLaurentCotangent_inverse, map_neg, map_smul,
      actualProjectiveLineLaurentCotangentFrame_coordinate, smul_eq_mul, mul_one]
    rfl
  · rw [show lineLaurentPolynomial K true (Polynomial.X : K[X]) = (T 1 : L K) by
        simp [lineLaurentPolynomial],
      actualProjectiveLineLaurentCotangentFrame_coordinate]
    rfl

end WP.AlgebraicGeometry.ProjectiveH1
