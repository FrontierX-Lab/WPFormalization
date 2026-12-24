import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeParameterNormalForm
import Mathlib.Algebra.Polynomial.Laurent

/-! Both Laurent coordinate restrictions of the universal node, over any ring. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Polynomial WP.Geometry.NodeAlgebra
open scoped Polynomial.Bivariate TensorProduct
namespace WP.AlgebraicGeometry.UniversalSmoothing
namespace NodeLaurent
variable (R : Type*) [CommRing R] (a : R)

abbrev NodeRing := NodeTensor.CoordinateRing R a

def xValue (b : Bool) : LaurentPolynomial R :=
  if b then LaurentPolynomial.C a * LaurentPolynomial.T (-1) else LaurentPolynomial.T 1
def yValue (b : Bool) : LaurentPolynomial R :=
  if b then LaurentPolynomial.T 1 else LaurentPolynomial.C a * LaurentPolynomial.T (-1)

def planeMap (b : Bool) : R[X][Y] →ₐ[R] LaurentPolynomial R where
  __ := Polynomial.eval₂RingHom
    (Polynomial.eval₂RingHom LaurentPolynomial.C (xValue R a b)) (yValue R a b)
  commutes' r := by simp

@[simp] theorem planeMap_inner (b : Bool) : planeMap R a b (innerX R) = xValue R a b := by
  simp [planeMap, innerX]
@[simp] theorem planeMap_outer (b : Bool) : planeMap R a b (outerY R) = yValue R a b := by
  simp [planeMap, outerY]
@[simp] theorem planeMap_constant (b : Bool) (r : R) :
    planeMap R a b (C (C r)) = LaurentPolynomial.C r := by simp [planeMap]

theorem planeMap_equation (b : Bool) : planeMap R a b (NodeTensor.equation R a) = 0 := by
  rw [NodeTensor.equation, map_sub, map_mul, planeMap_inner, planeMap_outer]
  rw [planeMap_constant]
  cases b <;> simp [xValue, yValue]

def coordinateMap (b : Bool) : NodeRing R a →ₐ[R] LaurentPolynomial R :=
  Ideal.Quotient.liftₐ (NodeTensor.equationIdeal R a) (planeMap R a b) (by
    change NodeTensor.equationIdeal R a ≤ RingHom.ker (planeMap R a b).toRingHom
    rw [NodeTensor.equationIdeal, Ideal.span_le]
    rintro _ ⟨rfl⟩
    exact planeMap_equation R a b)

@[simp] theorem coordinateMap_mk (b : Bool) (p : R[X][Y]) :
    coordinateMap R a b (Ideal.Quotient.mk (NodeTensor.equationIdeal R a) p) =
      planeMap R a b p := rfl

/-- The universal quotient basis is the actual base change at `T=a`, with no field condition. -/
def nodeBasis : Module.Basis ℤ R (NodeRing R a) := by
  letI : Algebra (Polynomial R) R := (Polynomial.evalRingHom a).toAlgebra
  letI : Module (Polynomial R) R := (Polynomial.evalRingHom a).toAlgebra.toModule
  letI : SMul (Polynomial R) R := (Polynomial.evalRingHom a).toAlgebra.toSMul
  have hv : NodeTensor.value R R = a := by
    change Polynomial.eval a (Polynomial.X : Polynomial R) = a
    exact Polynomial.eval_X
  exact (NodeTensor.quotientBasis R R).map
    (Ideal.quotientEquivAlgOfEq R (congrArg (NodeTensor.equationIdeal R) hv)).toLinearEquiv

theorem nodeBasis_apply (d : ℤ) :
    nodeBasis R a d = Ideal.Quotient.mk (NodeTensor.equationIdeal R a) (axisMonomial R d) := by
  let : Algebra (Polynomial R) R[X][Y] :=
    WP.AlgebraicGeometry.UniversalSmoothing.parameterAlgebra R
  let : Module (Polynomial R) R[X][Y] :=
    WP.AlgebraicGeometry.UniversalSmoothing.parameterModule R
  let : SMul (Polynomial R) R[X][Y] :=
    WP.AlgebraicGeometry.UniversalSmoothing.parameterSMul R
  let : Algebra (Polynomial R) R := (Polynomial.evalRingHom a).toAlgebra
  let : Module (Polynomial R) R := (Polynomial.evalRingHom a).toAlgebra.toModule
  let : SMul (Polynomial R) R := (Polynomial.evalRingHom a).toAlgebra.toSMul
  have hv : NodeTensor.value R R = a := by
    change Polynomial.eval a (Polynomial.X : Polynomial R) = a
    exact Polynomial.eval_X
  let E := Ideal.quotientEquivAlgOfEq R (congrArg (NodeTensor.equationIdeal R) hv)
  change E ((NodeTensor.quotientBasis R R) d) = _
  rw [NodeTensor.quotientBasis, Module.Basis.map_apply, baseChangedParameterBasis_apply]
  change E (NodeTensor.tensorToQuotient R R (1 ⊗ₜ[Polynomial R] axisMonomial R d)) = _
  rw [NodeTensor.tensorToQuotient_tmul, map_one, one_mul]
  change E (Ideal.Quotient.mk _ (NodeTensor.coefficientPlaneMap R R (axisMonomial R d))) = _
  rw [Ideal.quotientEquivAlgOfEq_mk]
  have hc : (algebraMap (Polynomial R) R).comp Polynomial.C = RingHom.id R := by
    ext r
    change Polynomial.eval a (Polynomial.C r) = r
    exact Polynomial.eval_C
  simp [NodeTensor.coefficientPlaneMap, hc]

theorem axisMonomial_nat (n : ℕ) : axisMonomial R (n : ℤ) = innerX R ^ n := by
  simp [axisMonomial, innerX, C_pow, monomial_one_right_eq_X_pow]

theorem axisMonomial_neg_nat (n : ℕ) : axisMonomial R (-(n : ℤ)) = outerY R ^ n := by
  simp [axisMonomial, outerY, monomial_one_right_eq_X_pow]

theorem coordinateMap_basis_nat (b : Bool) (n : ℕ) :
    coordinateMap R a b (nodeBasis R a (n : ℤ)) = xValue R a b ^ n := by
  rw [nodeBasis_apply, axisMonomial_nat, coordinateMap_mk, map_pow, planeMap_inner]

theorem coordinateMap_basis_neg_nat (b : Bool) (n : ℕ) :
    coordinateMap R a b (nodeBasis R a (-(n : ℤ))) = yValue R a b ^ n := by
  rw [nodeBasis_apply, axisMonomial_neg_nat, coordinateMap_mk, map_pow, planeMap_outer]

def laurentCoefficient (d : ℤ) : LaurentPolynomial R →ₗ[R] R where
  toFun f := f.coeff d
  map_add' f g := by simp
  map_smul' r f := by simp

theorem positive_coefficient_map :
    ∀ n : ℕ, (laurentCoefficient R (n : ℤ)).comp (coordinateMap R a false).toLinearMap =
      (nodeBasis R a).coord (n : ℤ) := by
  intro n
  apply (nodeBasis R a).ext
  intro d
  cases d with
  | ofNat m =>
    simp [LinearMap.comp_apply, laurentCoefficient, coordinateMap_basis_nat, xValue,
      Module.Basis.coord_apply, Finsupp.single_apply, eq_comm]
  | negSucc m =>
    have he : (Int.negSucc m : ℤ) = -((m + 1 : ℕ) : ℤ) := by omega
    have hne : -((m + 1 : ℕ) : ℤ) ≠ (n : ℤ) := by omega
    change (coordinateMap R a false (nodeBasis R a (Int.negSucc m))).coeff (n : ℤ) =
      (nodeBasis R a).repr (nodeBasis R a (Int.negSucc m)) (n : ℤ)
    rw [Module.Basis.repr_self, he, coordinateMap_basis_neg_nat]
    simp only [yValue, Bool.false_eq_true, ↓reduceIte, mul_pow, LaurentPolynomial.T_pow,
      Int.mul_neg, Int.mul_one]
    rw [← map_pow, ← LaurentPolynomial.single_eq_C_mul_T]
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, hne, ↓reduceIte]

theorem negative_power_coefficient (n m : ℕ) (hm : 0 < m) :
    ((LaurentPolynomial.C a * LaurentPolynomial.T (-1)) ^ m).coeff (n : ℤ) = 0 := by
  have hne : (m : ℤ) * (-1) ≠ (n : ℤ) := by omega
  rw [mul_pow, ← map_pow, LaurentPolynomial.T_pow, ← LaurentPolynomial.single_eq_C_mul_T]
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, hne, ↓reduceIte]

theorem negative_coefficient_map :
    ∀ n : ℕ, (laurentCoefficient R (n : ℤ)).comp (coordinateMap R a true).toLinearMap =
      (nodeBasis R a).coord (-(n : ℤ)) := by
  intro n
  apply (nodeBasis R a).ext
  intro d
  change (coordinateMap R a true (nodeBasis R a d)).coeff (n : ℤ) =
    (nodeBasis R a).repr (nodeBasis R a d) (-(n : ℤ))
  rw [Module.Basis.repr_self]
  cases d with
  | ofNat m =>
    change (coordinateMap R a true (nodeBasis R a (m : ℤ))).coeff (n : ℤ) =
      (Finsupp.single (m : ℤ) (1 : R)) (-(n : ℤ))
    rw [coordinateMap_basis_nat]
    cases m with
    | zero =>
      change (1 : LaurentPolynomial R).coeff (n : ℤ) =
        (Finsupp.single (0 : ℤ) (1 : R)) (-(n : ℤ))
      rw [← LaurentPolynomial.T_zero]
      have he : ((0 : ℤ) = -(n : ℤ)) ↔ (0 : ℤ) = (n : ℤ) := by omega
      simp only [LaurentPolynomial.T_apply, Finsupp.single_apply, he]
    | succ m =>
      have hne : ((m + 1 : ℕ) : ℤ) ≠ -(n : ℤ) := by omega
      change ((LaurentPolynomial.C a * LaurentPolynomial.T (-1)) ^ (m + 1)).coeff
        (n : ℤ) = _
      rw [negative_power_coefficient R a n (m + 1) (by omega)]
      simp only [Finsupp.single_apply, hne, ↓reduceIte]
  | negSucc m =>
    have he : (Int.negSucc m : ℤ) = -((m + 1 : ℕ) : ℤ) := by omega
    rw [he, coordinateMap_basis_neg_nat]
    simp only [yValue, ↓reduceIte, LaurentPolynomial.T_pow, Int.mul_one,
      LaurentPolynomial.T_apply, Finsupp.single_apply, neg_inj]

/-- No single Laurent localization is claimed injective. Both normal-form axes
are recovered by the two positive coefficient families, even when `a` is a zero-divisor. -/
theorem coordinate_jointly_injective :
    Function.Injective (fun r : NodeRing R a =>
      (coordinateMap R a false r, coordinateMap R a true r)) := by
  intro r s h
  apply (nodeBasis R a).repr.injective
  ext d
  cases d with
  | ofNat n =>
    have hr := DFunLike.congr_fun (positive_coefficient_map R a n) r
    have hs := DFunLike.congr_fun (positive_coefficient_map R a n) s
    have he := congrArg (fun p => p.1.coeff (n : ℤ)) h
    exact hr.symm.trans (he.trans hs)
  | negSucc n =>
    have hr := DFunLike.congr_fun (negative_coefficient_map R a (n + 1)) r
    have hs := DFunLike.congr_fun (negative_coefficient_map R a (n + 1)) s
    have he := congrArg (fun p => p.2.coeff ((n + 1 : ℕ) : ℤ)) h
    have hd : (Int.negSucc n : ℤ) = -((n + 1 : ℕ) : ℤ) := by omega
    simpa only [Module.Basis.coord_apply, hd] using hr.symm.trans (he.trans hs)

end NodeLaurent
end WP.AlgebraicGeometry.UniversalSmoothing
