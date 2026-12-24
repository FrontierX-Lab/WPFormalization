import Papers.WP.Proof.Geometry.Node.NodeSmoothingAlgebra
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! The actual `T ↦ xy` parameter module, with its diagonal monomial normal form. -/
noncomputable section
namespace WP.AlgebraicGeometry.UniversalSmoothing
open Polynomial WP.Geometry WP.Geometry.NodeAlgebra
open scoped Polynomial.Bivariate
variable (K : Type*) [CommRing K]

def polynomialCoefficientEquiv : Polynomial K ≃ₗ[K] (ℕ →₀ K) :=
  (Polynomial.basisMonomials K).repr

theorem polynomialCoefficientEquiv_monomial (n : ℕ) (c : K) :
    polynomialCoefficientEquiv K (monomial n c) = Finsupp.single n c := rfl

/-- An outer/inner monomial has a diagonal degree and an axis degree. -/
def diagonalIndex : (ℕ × ℕ) ≃ (ℤ × ℕ) where
  toFun ji := ((ji.2 : ℤ) - ji.1, min ji.1 ji.2)
  invFun dm := (dm.2 + (-dm.1).toNat, dm.2 + dm.1.toNat)
  left_inv := by rintro ⟨j, i⟩; dsimp; congr <;> omega
  right_inv := by rintro ⟨d, m⟩; dsimp; congr <;> omega

def bivariateCoefficientEquiv : K[X][Y] ≃ₗ[K] (ℕ × ℕ →₀ K) :=
  ((polynomialCoefficientEquiv (Polynomial K)).restrictScalars K).trans
    ((Finsupp.mapRange.linearEquiv (polynomialCoefficientEquiv K)).trans
      (Finsupp.curryLinearEquiv K).symm)

def diagonalCoefficientEquiv : K[X][Y] ≃ₗ[K] (ℤ →₀ Polynomial K) :=
  (bivariateCoefficientEquiv K).trans
    ((Finsupp.domLCongr diagonalIndex).trans
      ((Finsupp.curryLinearEquiv K).trans
        (Finsupp.mapRange.linearEquiv (polynomialCoefficientEquiv K).symm)))

theorem diagonalCoefficientEquiv_monomial (j i : ℕ) (c : K) :
    diagonalCoefficientEquiv K (monomial j (monomial i c)) =
      Finsupp.single ((i : ℤ) - j) (monomial (min j i) c) := by
  simp [diagonalCoefficientEquiv, bivariateCoefficientEquiv,
    polynomialCoefficientEquiv, Polynomial.basisMonomials,
    Finsupp.curryLinearEquiv, Finsupp.domLCongr, diagonalIndex]
  rfl

def axisMonomial (d : ℤ) : K[X][Y] :=
  monomial (-d).toNat (monomial d.toNat 1)

theorem parameterMap_monomial (m : ℕ) (c : K) :
    WP.Geometry.NodeSmoothing.parameterMap K (monomial m c) =
      monomial m (monomial m c) := by
  rw [WP.Geometry.NodeSmoothing.parameterMap, aeval_monomial]
  change C (C c) * (C X * X) ^ m = _
  rw [mul_pow, ← C_pow, ← mul_assoc, ← C_mul,
    C_mul_X_pow_eq_monomial, C_mul_X_pow_eq_monomial]

local instance parameterAlgebra : Algebra K[X] K[X][Y] :=
  (WP.Geometry.NodeSmoothing.parameterMap K).toRingHom.toAlgebra
local instance parameterModule : Module K[X] K[X][Y] :=
  (WP.Geometry.NodeSmoothing.parameterMap K).toRingHom.toAlgebra.toModule
local instance parameterSMul : SMul K[X] K[X][Y] :=
  (WP.Geometry.NodeSmoothing.parameterMap K).toRingHom.toAlgebra.toSMul

theorem parameter_smul_axis (d : ℤ) (m : ℕ) (c : K) :
    (monomial m c : K[X]) • axisMonomial K d =
      monomial (m + (-d).toNat) (monomial (m + d.toNat) c) := by
  change WP.Geometry.NodeSmoothing.parameterMap K (monomial m c) * axisMonomial K d = _
  rw [parameterMap_monomial]
  simp [axisMonomial, monomial_mul_monomial]

def diagonalAssembly : (ℤ →₀ Polynomial K) →ₗ[Polynomial K] K[X][Y] :=
  Finsupp.linearCombination (Polynomial K) (axisMonomial K)

theorem diagonalAssembly_eq_inverse (s : ℤ →₀ Polynomial K) :
    diagonalAssembly K s = (diagonalCoefficientEquiv K).symm s := by
  have he : (diagonalAssembly K).toAddMonoidHom =
      (diagonalCoefficientEquiv K).symm.toAddMonoidHom := by
    apply Finsupp.addHom_ext
    intro d p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simpa only [map_add, Finsupp.single_add] using congrArg₂ (· + ·) hp hq
    | monomial m c =>
      apply (diagonalCoefficientEquiv K).injective
      change diagonalCoefficientEquiv K
        (diagonalAssembly K (Finsupp.single d (monomial m c))) =
          diagonalCoefficientEquiv K
            ((diagonalCoefficientEquiv K).symm (Finsupp.single d (monomial m c)))
      rw [LinearEquiv.apply_symm_apply]
      change diagonalCoefficientEquiv K
        (Finsupp.linearCombination (Polynomial K) (axisMonomial K)
          (Finsupp.single d (monomial m c))) = _
      rw [Finsupp.linearCombination_single, parameter_smul_axis,
        diagonalCoefficientEquiv_monomial]
      have hd : ((m + d.toNat : ℕ) : ℤ) - ((m + (-d).toNat : ℕ) : ℤ) = d := by
        omega
      have hm : min (m + (-d).toNat) (m + d.toNat) = m := by omega
      rw [hd, hm]
  exact DFunLike.congr_fun he s

def parameterAssemblyEquiv : (ℤ →₀ Polynomial K) ≃ₗ[Polynomial K] K[X][Y] :=
  LinearEquiv.ofBijective (diagonalAssembly K) (by
    convert (diagonalCoefficientEquiv K).symm.bijective using 1
    funext s
    exact diagonalAssembly_eq_inverse K s)

/-- A basis for the ORIGINAL parameter action, not coefficient inclusion. -/
def parameterBasis : Module.Basis ℤ (Polynomial K) K[X][Y] :=
  Module.Basis.ofRepr (parameterAssemblyEquiv K).symm

theorem parameterBasis_apply (d : ℤ) : parameterBasis K d = axisMonomial K d := by
  change diagonalAssembly K (Finsupp.single d 1) = _
  simp only [diagonalAssembly, Finsupp.linearCombination_single]
  change WP.Geometry.NodeSmoothing.parameterMap K 1 * axisMonomial K d = _
  rw [map_one, one_mul]

theorem parameterBasis_repr (f : K[X][Y]) :
    (parameterBasis K).repr f = diagonalCoefficientEquiv K f := by
  apply (parameterAssemblyEquiv K).injective
  change parameterAssemblyEquiv K ((parameterAssemblyEquiv K).symm f) = _
  rw [LinearEquiv.apply_symm_apply]
  change f = diagonalAssembly K (diagonalCoefficientEquiv K f)
  rw [diagonalAssembly_eq_inverse, LinearEquiv.symm_apply_apply]

theorem parameterBasis_repr_monomial (j i : ℕ) (c : K) :
    (parameterBasis K).repr (monomial j (monomial i c)) =
      Finsupp.single ((i : ℤ) - j) (monomial (min j i) c) := by
  rw [parameterBasis_repr, diagonalCoefficientEquiv_monomial]

open scoped TensorProduct
variable (R : Type*) [CommRing R] [Algebra (Polynomial K) R]

/-- Every commutative algebra, including the zero ring, has the same tensor basis.
There is no flatness condition on the base change. -/
def baseChangedParameterBasis :
    Module.Basis ℤ R (R ⊗[Polynomial K] K[X][Y]) :=
  (parameterBasis K).baseChange R

theorem baseChangedParameterBasis_apply (d : ℤ) :
    baseChangedParameterBasis K R d = 1 ⊗ₜ[Polynomial K] axisMonomial K d := by
  rw [baseChangedParameterBasis, Module.Basis.baseChange_apply, parameterBasis_apply]

theorem baseChangedParameterBasis_repr_tmul (r : R) (j i : ℕ) (c : K) (d : ℤ) :
    (baseChangedParameterBasis K R).repr (r ⊗ₜ[Polynomial K] monomial j (monomial i c)) d =
      (Finsupp.single ((i : ℤ) - j) (monomial (min j i) c) d) • r := by
  rw [baseChangedParameterBasis, Module.Basis.baseChange_repr_tmul,
    parameterBasis_repr_monomial]


namespace NodeTensor
variable (L : Type*) [CommRing L] [Algebra (Polynomial K) L]

/-- This quotient and both tensor maps use only commutative rings. -/
def equation (A : Type*) [CommRing A] (a : A) : A[X][Y] :=
  innerX A * outerY A - C (C a)
def equationIdeal (A : Type*) [CommRing A] (a : A) : Ideal A[X][Y] :=
  Ideal.span {equation A a}
abbrev CoordinateRing (A : Type*) [CommRing A] (a : A) :=
  A[X][Y] ⧸ equationIdeal A a
abbrev value : L := algebraMap (Polynomial K) L X
abbrev QuotientRing := CoordinateRing L (value K L)
abbrev LeftTensor := L ⊗[Polynomial K] K[X][Y]

def coefficientPlaneMap : K[X][Y] →+* L[X][Y] :=
  Polynomial.mapRingHom (Polynomial.mapRingHom
    ((algebraMap (Polynomial K) L).comp Polynomial.C))

@[simp] theorem coefficientPlaneMap_inner : coefficientPlaneMap K L (innerX K) =
    innerX L := by simp [coefficientPlaneMap, innerX]
@[simp] theorem coefficientPlaneMap_outer : coefficientPlaneMap K L (outerY K) =
    outerY L := by simp [coefficientPlaneMap, outerY]
@[simp] theorem coefficientPlaneMap_constant (a : K) :
    coefficientPlaneMap K L (C (C a)) = C (C (algebraMap (Polynomial K) L (C a))) := by
  simp [coefficientPlaneMap]

theorem coordinate_relation (A : Type*) [CommRing A] (a : A) :
    Ideal.Quotient.mk (equationIdeal A a) (innerX A) *
      Ideal.Quotient.mk (equationIdeal A a) (outerY A) =
        algebraMap A (CoordinateRing A a) a := by
  have h : Ideal.Quotient.mk (equationIdeal A a) (equation A a) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  change Ideal.Quotient.mk _ (innerX A * outerY A - C (C a)) = 0 at h
  rw [map_sub, map_mul] at h
  exact sub_eq_zero.mp h

def toQuotient : K[X][Y] →+* QuotientRing K L :=
  (Ideal.Quotient.mk (equationIdeal L (value K L))).comp
    (coefficientPlaneMap K L)

@[simp] theorem toQuotient_inner : toQuotient K L (innerX K) =
    Ideal.Quotient.mk (equationIdeal L (value K L)) (innerX L) := by
  simp only [toQuotient, RingHom.comp_apply, coefficientPlaneMap_inner]
@[simp] theorem toQuotient_outer : toQuotient K L (outerY K) =
    Ideal.Quotient.mk (equationIdeal L (value K L)) (outerY L) := by
  simp only [toQuotient, RingHom.comp_apply, coefficientPlaneMap_outer]

theorem toQuotient_constant (a : K) : toQuotient K L (C (C a)) =
    algebraMap L (QuotientRing K L) (algebraMap (Polynomial K) L (C a)) := by
  rw [toQuotient, RingHom.comp_apply, coefficientPlaneMap_constant]
  rfl

theorem parameter_compat : (toQuotient K L).comp (NodeSmoothing.parameterMap K).toRingHom =
    algebraMap (Polynomial K) (QuotientRing K L) := by
  apply Polynomial.ringHom_ext'
  · apply RingHom.ext
    intro a
    change toQuotient K L (NodeSmoothing.parameterMap K (C a)) = _
    have hc : NodeSmoothing.parameterMap K (C a) = C (C a) :=
      (NodeSmoothing.parameterMap K).commutes a
    rw [hc, toQuotient_constant]
    rfl
  · change toQuotient K L (NodeSmoothing.parameterMap K X) = _
    rw [NodeSmoothing.parameterMap_X, map_mul, toQuotient_inner, toQuotient_outer]
    exact coordinate_relation L (value K L)

def toQuotientAlgHom : K[X][Y] →ₐ[Polynomial K] QuotientRing K L where
  __ := toQuotient K L
  commutes' p := RingHom.congr_fun (parameter_compat K L) p

def tensorToQuotient : LeftTensor K L →ₐ[L] QuotientRing K L :=
  Algebra.TensorProduct.liftEquivRight (Polynomial K) L K[X][Y] (QuotientRing K L)
    (toQuotientAlgHom K L)

@[simp] theorem tensorToQuotient_tmul (a : L) (f : K[X][Y]) :
    tensorToQuotient K L (a ⊗ₜ[Polynomial K] f) =
      algebraMap L (QuotientRing K L) a * toQuotient K L f := by
  simp only [tensorToQuotient, Algebra.TensorProduct.liftEquivRight_apply,
    Algebra.TensorProduct.lift_tmul]
  rfl

def planeToTensor : L[X][Y] →ₐ[L] LeftTensor K L where
  __ := Polynomial.eval₂RingHom
    (Polynomial.eval₂RingHom (algebraMap L (LeftTensor K L))
      (1 ⊗ₜ[Polynomial K] innerX K)) (1 ⊗ₜ[Polynomial K] outerY K)
  commutes' a := by simp

@[simp] theorem planeToTensor_inner : planeToTensor K L (innerX L) =
    1 ⊗ₜ[Polynomial K] innerX K := by simp [planeToTensor, innerX]
@[simp] theorem planeToTensor_outer : planeToTensor K L (outerY L) =
    1 ⊗ₜ[Polynomial K] outerY K := by simp [planeToTensor, outerY]

theorem tensor_relation : (1 ⊗ₜ[Polynomial K] innerX K : LeftTensor K L) *
    (1 ⊗ₜ[Polynomial K] outerY K) = algebraMap L (LeftTensor K L) (value K L) := by
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  change (1 : L) ⊗ₜ[Polynomial K] (innerX K * outerY K) = _
  rw [← NodeSmoothing.parameterMap_X]
  exact (Algebra.TensorProduct.tmul_one_eq_one_tmul (R := Polynomial K) (A := L)
    (B := K[X][Y]) X).symm

theorem planeToTensor_equation : planeToTensor K L (equation L (value K L)) = 0 := by
  rw [equation, map_sub, map_mul, planeToTensor_inner, planeToTensor_outer,
    tensor_relation]
  change algebraMap L (LeftTensor K L) (value K L) -
    planeToTensor K L (algebraMap L L[X][Y] (value K L)) = 0
  rw [AlgHom.commutes, sub_self]

def quotientToTensor : QuotientRing K L →ₐ[L] LeftTensor K L :=
  Ideal.Quotient.liftₐ (equationIdeal L (value K L)) (planeToTensor K L) (by
    change equationIdeal L (value K L) ≤ RingHom.ker (planeToTensor K L).toRingHom
    rw [equationIdeal, Ideal.span_le]
    rintro _ ⟨rfl⟩
    exact planeToTensor_equation K L)

@[simp] theorem quotientToTensor_mk (p : L[X][Y]) : quotientToTensor K L
    (Ideal.Quotient.mk (equationIdeal L (value K L)) p) = planeToTensor K L p := rfl


theorem backward_forward_right (f : K[X][Y]) : quotientToTensor K L (toQuotient K L f) =
    1 ⊗ₜ[Polynomial K] f := by
  have h : (quotientToTensor K L).toRingHom.comp (toQuotient K L) =
      (Algebra.TensorProduct.includeRight : K[X][Y] →ₐ[Polynomial K] LeftTensor K L).toRingHom := by
    apply Polynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext'
      · apply RingHom.ext
        intro a
        change quotientToTensor K L (toQuotient K L (C (C a))) = _
        rw [toQuotient_constant, AlgHom.commutes]
        change algebraMap (Polynomial K) L (C a) ⊗ₜ[Polynomial K] (1 : K[X][Y]) =
          1 ⊗ₜ[Polynomial K] C (C a)
        have hh := Algebra.TensorProduct.tmul_one_eq_one_tmul (R := Polynomial K)
          (A := L) (B := K[X][Y]) (C a)
        have hp : algebraMap (Polynomial K) K[X][Y] (C a) = C (C a) :=
          (NodeSmoothing.parameterMap K).commutes a
        rw [hp] at hh
        exact hh
      · change quotientToTensor K L (toQuotient K L (innerX K)) = _
        rw [toQuotient_inner, quotientToTensor_mk, planeToTensor_inner]
        rfl
    · change quotientToTensor K L (toQuotient K L (outerY K)) = _
      rw [toQuotient_outer, quotientToTensor_mk, planeToTensor_outer]
      rfl
  exact RingHom.congr_fun h f

theorem backward_forward (t : LeftTensor K L) :
    quotientToTensor K L (tensorToQuotient K L t) = t := by
  induction t using TensorProduct.inductionOn with
  | add t s ht hs => simp only [map_add, ht, hs]
  | tmul a f =>
    rw [tensorToQuotient_tmul, map_mul, AlgHom.commutes, backward_forward_right]
    change (a ⊗ₜ[Polynomial K] (1 : K[X][Y])) * (1 ⊗ₜ[Polynomial K] f) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

theorem forward_backward (t : QuotientRing K L) :
    tensorToQuotient K L (quotientToTensor K L t) = t := by
  have h : (tensorToQuotient K L).comp (planeToTensor K L) =
      Ideal.Quotient.mkₐ L (equationIdeal L (value K L)) := by
    apply AlgHom.coe_ringHom_injective
    apply Polynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext'
      · apply RingHom.ext
        intro a
        change tensorToQuotient K L (planeToTensor K L (algebraMap L L[X][Y] a)) = _
        rw [AlgHom.commutes, AlgHom.commutes]
        rfl
      · change tensorToQuotient K L (planeToTensor K L (innerX L)) = _
        rw [planeToTensor_inner, tensorToQuotient_tmul, map_one, one_mul, toQuotient_inner]
        rfl
    · change tensorToQuotient K L (planeToTensor K L (outerY L)) = _
      rw [planeToTensor_outer, tensorToQuotient_tmul, map_one, one_mul, toQuotient_outer]
      rfl
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective t
  rw [quotientToTensor_mk]
  exact AlgHom.congr_fun h p

def leftTensorEquiv : LeftTensor K L ≃ₐ[L] QuotientRing K L where
  __ := tensorToQuotient K L
  invFun := quotientToTensor K L
  left_inv := backward_forward K L
  right_inv := forward_backward K L

/-- The right L scalar is transported by the genuine tensor commutation map. -/
def rightToLeft :
    letI : Algebra L (K[X][Y] ⊗[Polynomial K] L) := Algebra.TensorProduct.rightAlgebra
    K[X][Y] ⊗[Polynomial K] L ≃ₐ[L] LeftTensor K L := by
  letI : Algebra L (K[X][Y] ⊗[Polynomial K] L) := Algebra.TensorProduct.rightAlgebra
  exact { (Algebra.TensorProduct.comm (Polynomial K) K[X][Y] L).toRingEquiv with
    commutes' := fun _ => rfl }

def rightTensorEquiv :
    letI : Algebra L (K[X][Y] ⊗[Polynomial K] L) := Algebra.TensorProduct.rightAlgebra
    K[X][Y] ⊗[Polynomial K] L ≃ₐ[L] QuotientRing K L := by
  letI : Algebra L (K[X][Y] ⊗[Polynomial K] L) := Algebra.TensorProduct.rightAlgebra
  exact (rightToLeft K L).trans (leftTensorEquiv K L)

@[simp] theorem rightTensorEquiv_tmul (f : K[X][Y]) (a : L) :
    rightTensorEquiv K L (f ⊗ₜ[Polynomial K] a) =
      algebraMap L (QuotientRing K L) a * toQuotient K L f := by
  change tensorToQuotient K L (a ⊗ₜ[Polynomial K] f) = _
  exact tensorToQuotient_tmul K L a f

/-- The tensor normal form is transported to the genuine quotient ring. -/
def quotientBasis : Module.Basis ℤ L (QuotientRing K L) :=
  (baseChangedParameterBasis K L).map (leftTensorEquiv K L).toLinearEquiv

end NodeTensor

end WP.AlgebraicGeometry.UniversalSmoothing
