import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeGradedIncidenceScalarChange
import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeMarkedSymmetricFlatChange

/-! The homogeneous coordinates of the actual dual symmetric algebra on a flat changed chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open WP.Geometry.NodeAlgebra
open scoped Polynomial.Bivariate TensorProduct

namespace WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

variable {B : Type*} [CommRing B] (u v : B)

local instance extendedSymmetricOriginalRingCommRing : CommRing (OriginalRing u v) :=
  inferInstanceAs (CommRing (NodeTensor.CoordinateRing B (u * v)))

private abbrev A := OriginalRing u v
private abbrev D := Module.Dual (A u v) (MarkedNodeIdeal u v)

local instance extendedSymmetricGradedIncidenceRing : CommRing (GradedIncidenceAlgebra u v) :=
  Ideal.Quotient.commRing (gradedIncidenceIdeal u v)
local instance extendedSymmetricFirstPolynomialRing : CommRing (Polynomial (A u v)) := Polynomial.commRing
local instance extendedSymmetricSecondPolynomialRing : CommRing (A u v)[X][Y] := Polynomial.commRing
local instance extendedSymmetricIncidenceRing : CommRing (IncidenceAlgebra u v) :=
  Ideal.Quotient.commRing (incidenceIdeal u v)

private theorem originalGradedIncidence_left :
    markedNodeDualGradedIncidenceIso u v (SymmetricAlgebra.ι (A u v) (D u v) (markedNodeDualLeft u v)) =
      Ideal.Quotient.mk (gradedIncidenceIdeal u v) (MvPolynomial.X 0) := by
  have e : (markedNodeDualSymmetricAlgebraIso u v).symm (Ideal.Quotient.mk (incidenceIdeal u v) (innerX (A u v))) =
      SymmetricAlgebra.ι (A u v) (D u v) (markedNodeDualLeft u v) := by
    change Polynomial.aevalAeval (SymmetricAlgebra.ι (A u v) (D u v) (markedNodeDualLeft u v))
      (SymmetricAlgebra.ι (A u v) (D u v) (markedNodeDualRight u v)) (innerX (A u v)) = _
    exact Polynomial.aevalAeval_X _ _
  rw [← e, markedNodeDualGradedIncidenceIso, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply, Ideal.quotientEquivAlg_mk]
  change Ideal.Quotient.mk (gradedIncidenceIdeal u v)
    (Polynomial.Bivariate.equivMvPolynomial (A u v) (innerX (A u v))) = _
  rw [innerX, Polynomial.Bivariate.equivMvPolynomial_C_X]

private theorem originalGradedIncidence_right :
    markedNodeDualGradedIncidenceIso u v (SymmetricAlgebra.ι (A u v) (D u v) (markedNodeDualRight u v)) =
      Ideal.Quotient.mk (gradedIncidenceIdeal u v) (MvPolynomial.X 1) := by
  have e : (markedNodeDualSymmetricAlgebraIso u v).symm (Ideal.Quotient.mk (incidenceIdeal u v) (outerY (A u v))) =
      SymmetricAlgebra.ι (A u v) (D u v) (markedNodeDualRight u v) := by
    change Polynomial.aevalAeval (SymmetricAlgebra.ι (A u v) (D u v) (markedNodeDualLeft u v))
      (SymmetricAlgebra.ι (A u v) (D u v) (markedNodeDualRight u v)) (outerY (A u v)) = _
    exact Polynomial.aevalAeval_Y _ _
  rw [← e, markedNodeDualGradedIncidenceIso, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply, Ideal.quotientEquivAlg_mk]
  change Ideal.Quotient.mk (gradedIncidenceIdeal u v)
    (Polynomial.Bivariate.equivMvPolynomial (A u v) (outerY (A u v))) = _
  rw [outerY, Polynomial.Bivariate.equivMvPolynomial_X]

theorem markedNodeDualGradedIncidenceIso_left :
    markedNodeDualGradedIncidenceIso u v (SymmetricAlgebra.ι (A u v) (D u v) (markedNodeDualLeft u v)) =
      Ideal.Quotient.mk (gradedIncidenceIdeal u v) (MvPolynomial.X 0) :=
  originalGradedIncidence_left u v

theorem markedNodeDualGradedIncidenceIso_right :
    markedNodeDualGradedIncidenceIso u v (SymmetricAlgebra.ι (A u v) (D u v) (markedNodeDualRight u v)) =
      Ideal.Quotient.mk (gradedIncidenceIdeal u v) (MvPolynomial.X 1) :=
  originalGradedIncidence_right u v

variable (S : Type*) [CommRing S] [Algebra (A u v) S] [Module.Flat (A u v) S]

private abbrev E := Module.Dual S (extendedMarkedNodeIdeal u v S)

/-- The extended graded incidence quotient presents the actual dual symmetric algebra on each flat chart. -/
def markedNodeDualExtendedGradedIncidenceIso :
    SymmetricAlgebra S (E u v S) ≃ₐ[S] ExtendedGradedIncidenceAlgebra u v S :=
  (markedNodeSymmetricAlgebraFlatExtensionEquiv u v S).symm.trans
    ((Algebra.TensorProduct.congr (AlgEquiv.refl : S ≃ₐ[S] S) (markedNodeDualGradedIncidenceIso u v)).trans
      (gradedIncidenceAlgebraScalarChange u v S))

private theorem extendedGradedIncidence_tmul (F : D u v) :
    markedNodeDualExtendedGradedIncidenceIso u v S
      (SymmetricAlgebra.ι S (E u v S) (markedNodeDualFlatExtensionEquiv u v S ((1 : S) ⊗ₜ[A u v] F))) =
    gradedIncidenceAlgebraScalarChange u v S
      ((1 : S) ⊗ₜ[A u v] markedNodeDualGradedIncidenceIso u v (SymmetricAlgebra.ι (A u v) (D u v) F)) := by
  rw [← markedNodeSymmetricAlgebraFlatExtensionEquiv_tmul_ι, markedNodeDualExtendedGradedIncidenceIso,
    AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply, AlgEquiv.trans_apply, Algebra.TensorProduct.congr_apply,
    Algebra.TensorProduct.map_tmul]
  rfl

/-- The left degree-one coordinate comes from the left actual dual section under flat change. -/
theorem markedNodeDualExtendedGradedIncidenceIso_left :
    markedNodeDualExtendedGradedIncidenceIso u v S
      (SymmetricAlgebra.ι S (E u v S)
        (markedNodeDualFlatExtensionEquiv u v S ((1 : S) ⊗ₜ[A u v] markedNodeDualLeft u v))) =
      Ideal.Quotient.mk (extendedGradedIncidenceIdeal u v S) (MvPolynomial.X 0) := by
  rw [extendedGradedIncidence_tmul, originalGradedIncidence_left, gradedIncidenceAlgebraScalarChange_variable]

/-- The right degree-one coordinate comes from the right actual dual section under flat change. -/
theorem markedNodeDualExtendedGradedIncidenceIso_right :
    markedNodeDualExtendedGradedIncidenceIso u v S
      (SymmetricAlgebra.ι S (E u v S)
        (markedNodeDualFlatExtensionEquiv u v S ((1 : S) ⊗ₜ[A u v] markedNodeDualRight u v))) =
      Ideal.Quotient.mk (extendedGradedIncidenceIdeal u v S) (MvPolynomial.X 1) := by
  rw [extendedGradedIncidence_tmul, originalGradedIncidence_right, gradedIncidenceAlgebraScalarChange_variable]

end WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
