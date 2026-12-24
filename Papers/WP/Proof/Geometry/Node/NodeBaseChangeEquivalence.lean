import Papers.WP.Proof.Geometry.Node.NodeBaseChangeScalars
import Mathlib.RingTheory.TensorProduct.Maps

/-! Base change of the actual XY parameter algebra along T ↦ 0.
The tensor product is identified with the unchanged node coordinate ring.
The pure-tensor and branch formulas identify the canonical structure maps.
-/
noncomputable section
namespace WP.Geometry.NodeBaseChange
open Polynomial NodeAlgebra NodeSmoothing TensorProduct
open scoped Polynomial.Bivariate TensorProduct WP.Geometry.NodeBaseChange

variable (K : Type*) [CommRing K]

abbrev ZeroBaseChange := K[X][Y] ⊗[K[X]] K

/-- The quotient-tensor theorem is applied to the actual extended ideal (T)R=(XY). -/
def quotientToBaseChange : CoordinateRing K ≃ₐ[K[X][Y]] ZeroBaseChange K :=
  (Ideal.quotientEquivAlgOfEq K[X][Y] (map_originIdeal K).symm).trans
    ((Algebra.TensorProduct.quotIdealMapEquivTensorQuot K[X][Y] (originIdeal K)).trans
      (Algebra.TensorProduct.congr (AlgEquiv.refl : K[X][Y] ≃ₐ[K[X][Y]] K[X][Y])
        (originQuotientEquiv K)))

@[simp] theorem quotientToBaseChange_mk (f : K[X][Y]) :
    quotientToBaseChange K (Ideal.Quotient.mk (nodeIdeal K) f) = f ⊗ₜ[K[X]] (1 : K) := by
  simp [quotientToBaseChange, Algebra.TensorProduct.congr_apply]

def baseChangeEquiv : ZeroBaseChange K ≃ₐ[K] CoordinateRing K :=
  (quotientToBaseChange K).symm.restrictScalars K

theorem tmul_scalar (f : K[X][Y]) (c : K) :
    f ⊗ₜ[K[X]] c = (C (C c) * f) ⊗ₜ[K[X]] (1 : K) := by
  have h : ((C c) • f) ⊗ₜ[K[X]] (1 : K) = f ⊗ₜ[K[X]] ((C c) • (1 : K)) :=
    Quotient.sound' <| AddConGen.Rel.of _ _ <| TensorProduct.Eqv.of_smul (C c) f (1 : K)
  simp only [Algebra.smul_def, parameter_algebraMap, origin_algebraMap,
    Polynomial.coeff_C_zero, mul_one] at h
  simpa [parameterMap, Polynomial.algebraMap_eq] using h.symm

/-- This formula fixes the scalar convention as well as the quotient identification. -/
theorem baseChangeEquiv_tmul (f : K[X][Y]) (c : K) :
    baseChangeEquiv K (f ⊗ₜ[K[X]] c) =
      Ideal.Quotient.mk (nodeIdeal K) (C (C c) * f) := by
  change (quotientToBaseChange K).symm (f ⊗ₜ[K[X]] c) = _
  apply (quotientToBaseChange K).injective
  rw [AlgEquiv.apply_symm_apply, quotientToBaseChange_mk]
  exact tmul_scalar K f c

@[simp] theorem baseChangeEquiv_tmul_one (f : K[X][Y]) :
    baseChangeEquiv K (f ⊗ₜ[K[X]] (1 : K)) = Ideal.Quotient.mk (nodeIdeal K) f := by
  simp [baseChangeEquiv_tmul]

@[simp] theorem baseChangeEquiv_one_tmul (c : K) :
    baseChangeEquiv K ((1 : K[X][Y]) ⊗ₜ[K[X]] c) =
      algebraMap K (CoordinateRing K) c := by
  rw [baseChangeEquiv_tmul, mul_one]
  rfl

theorem baseChangeEquiv_comp_left :
    (baseChangeEquiv K).toRingHom.comp
      (Algebra.TensorProduct.includeLeftRingHom : K[X][Y] →+* ZeroBaseChange K) =
      Ideal.Quotient.mk (nodeIdeal K) := by
  apply RingHom.ext
  intro f
  exact baseChangeEquiv_tmul_one K f

theorem baseChangeEquiv_comp_right :
    (baseChangeEquiv K).toRingHom.comp
      (Algebra.TensorProduct.includeRight : K →ₐ[K[X]] ZeroBaseChange K).toRingHom =
      algebraMap K (CoordinateRing K) := by
  apply RingHom.ext
  intro c
  exact baseChangeEquiv_one_tmul K c

variable [IsDomain K]

def baseChangeBranchEquiv : ZeroBaseChange K ≃ₐ[K] branchAlgebra K :=
  (baseChangeEquiv K).trans (coordinateEquiv K)

@[simp] theorem baseChangeBranchEquiv_tmul_one (f : K[X][Y]) :
    baseChangeBranchEquiv K (f ⊗ₜ[K[X]] (1 : K)) = restrictBranches K f := by
  simp [baseChangeBranchEquiv]

def baseChangeResidue : ZeroBaseChange K →ₐ[K] K :=
  (nodeResidue K).comp (baseChangeEquiv K).toAlgHom

@[simp] theorem baseChangeResidue_tmul (f : K[X][Y]) (c : K) :
    baseChangeResidue K (f ⊗ₜ[K[X]] c) = c * (f.coeff 0).coeff 0 := by
  simp [baseChangeResidue, AlgHom.comp_apply, baseChangeEquiv_tmul]

end WP.Geometry.NodeBaseChange
