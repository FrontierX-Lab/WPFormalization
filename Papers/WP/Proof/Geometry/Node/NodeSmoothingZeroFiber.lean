import Papers.WP.Proof.Geometry.Node.NodeSmoothingAlgebra
import Papers.WP.Proof.Geometry.Node.NodeCoordinateEquivalence

/-! The zero-parameter ideal quotient of the same smoothing polynomial ring
is the previously constructed ordinary-node coordinate ring, with the same
branch restrictions and common-origin residue map.
-/
noncomputable section
namespace WP.Geometry.NodeSmoothing
open Polynomial NodeAlgebra
open scoped Polynomial.Bivariate

variable (K : Type*) [CommRing K]

def zeroParameterIdeal : Ideal K[X][Y] := Ideal.span {parameterMap K X}

theorem zeroParameterIdeal_eq_nodeIdeal : zeroParameterIdeal K = nodeIdeal K := by
  simp [zeroParameterIdeal, nodeIdeal]

abbrev ZeroParameterQuotient := K[X][Y] ⧸ zeroParameterIdeal K

def zeroCoordinateEquiv : ZeroParameterQuotient K ≃ₐ[K] CoordinateRing K :=
  Ideal.quotientEquivAlgOfEq K (zeroParameterIdeal_eq_nodeIdeal K)

@[simp] theorem zeroCoordinateEquiv_mk (f : K[X][Y]) :
    zeroCoordinateEquiv K (Ideal.Quotient.mk (zeroParameterIdeal K) f) =
      Ideal.Quotient.mk (nodeIdeal K) f := rfl

/-- The base coordinate really specializes to zero in this quotient. -/
theorem zeroParameter_baseMap :
    (Ideal.Quotient.mkₐ K (zeroParameterIdeal K)).comp (parameterMap K) =
      (Algebra.ofId K (ZeroParameterQuotient K)).comp (atOrigin K) := by
  apply Polynomial.algHom_ext
  simp only [AlgHom.comp_apply, atOrigin_apply, Polynomial.coeff_X_zero, map_zero]
  change Ideal.Quotient.mk (zeroParameterIdeal K) (parameterMap K X) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

variable [IsDomain K]

def zeroBranchEquiv : ZeroParameterQuotient K ≃ₐ[K] branchAlgebra K :=
  (zeroCoordinateEquiv K).trans (coordinateEquiv K)

@[simp] theorem zeroBranchEquiv_mk (f : K[X][Y]) :
    zeroBranchEquiv K (Ideal.Quotient.mk (zeroParameterIdeal K) f) = restrictBranches K f := rfl

def zeroLeftBranch : ZeroParameterQuotient K →ₐ[K] K[X] :=
  (leftBranch K).comp (zeroCoordinateEquiv K).toAlgHom

def zeroRightBranch : ZeroParameterQuotient K →ₐ[K] K[X] :=
  (rightBranch K).comp (zeroCoordinateEquiv K).toAlgHom

def zeroResidue : ZeroParameterQuotient K →ₐ[K] K :=
  (nodeResidue K).comp (zeroCoordinateEquiv K).toAlgHom

@[simp] theorem zeroLeftBranch_mk (f : K[X][Y]) :
    zeroLeftBranch K (Ideal.Quotient.mk (zeroParameterIdeal K) f) = f.coeff 0 := rfl

@[simp] theorem zeroRightBranch_mk (f : K[X][Y]) :
    zeroRightBranch K (Ideal.Quotient.mk (zeroParameterIdeal K) f) = rightRestriction K f := rfl

@[simp] theorem zeroResidue_mk (f : K[X][Y]) :
    zeroResidue K (Ideal.Quotient.mk (zeroParameterIdeal K) f) = (f.coeff 0).coeff 0 := rfl

theorem zeroResidue_eq_left (f : ZeroParameterQuotient K) :
    zeroResidue K f = atOrigin K (zeroLeftBranch K f) := rfl

theorem zeroResidue_eq_right (f : ZeroParameterQuotient K) :
    zeroResidue K f = atOrigin K (zeroRightBranch K f) :=
  nodeResidue_eq_right K (zeroCoordinateEquiv K f)

end WP.Geometry.NodeSmoothing
