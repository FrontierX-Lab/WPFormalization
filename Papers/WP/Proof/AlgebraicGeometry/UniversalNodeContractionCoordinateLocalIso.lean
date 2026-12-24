import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeSectionExpansion
import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeCoefficientBaseChange

/-! The actual contraction is unchanged on the two principal opens where an original node coordinate is a unit. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Polynomial WP.Geometry.NodeAlgebra
open WP.AlgebraicGeometry.UniversalSmoothing

namespace WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

variable {B : Type} [CommRing B] (u v : B)

private abbrev x (h : B) := Ideal.Quotient.mk (NodeTensor.equationIdeal B h) (innerX B)
private abbrev y (h : B) := Ideal.Quotient.mk (NodeTensor.equationIdeal B h) (outerY B)

local instance nodeChartRing (h : B) : CommRing (NodeTensor.CoordinateRing B h) :=
  Ideal.Quotient.commRing (NodeTensor.equationIdeal B h)

local instance nodeChartAlgebra (h : B) : Algebra B (NodeTensor.CoordinateRing B h) :=
  inferInstanceAs (Algebra B (Polynomial (Polynomial B) ⧸ NodeTensor.equationIdeal B h))

private theorem contractLeft_x :
    contractLeft u v (x (u * v)) = algebraMap B (LeftChart v) u * x v := by
  change Polynomial.aevalAeval (algebraMap B (LeftChart v) u * x v) (y v) (innerX B) = _
  exact Polynomial.aevalAeval_X _ _

private theorem contractLeft_y :
    contractLeft u v (y (u * v)) = y v := by
  change Polynomial.aevalAeval (algebraMap B (LeftChart v) u * x v) (y v) (outerY B) = _
  exact Polynomial.aevalAeval_Y _ _

private theorem contractRight_x :
    contractRight u v (x (u * v)) = x u := by
  change Polynomial.aevalAeval (x u) (algebraMap B (RightChart u) v * y u) (innerX B) = _
  exact Polynomial.aevalAeval_X _ _

private theorem contractRight_y :
    contractRight u v (y (u * v)) = algebraMap B (RightChart u) v * y u := by
  change Polynomial.aevalAeval (x u) (algebraMap B (RightChart u) v * y u) (outerY B) = _
  exact Polynomial.aevalAeval_Y _ _

/-- The actual contraction on both affine charts preserves the prescribed coordinate values. -/
theorem contractionChart_branchCoordinates :
    contractLeft u v (branchCoordinate (u * v) false) =
        algebraMap B (LeftChart v) u * branchCoordinate v false ∧
    contractLeft u v (branchCoordinate (u * v) true) = branchCoordinate v true ∧
    contractRight u v (branchCoordinate (u * v) false) = branchCoordinate u false ∧
    contractRight u v (branchCoordinate (u * v) true) =
        algebraMap B (RightChart u) v * branchCoordinate u true :=
  ⟨contractLeft_x u v, contractLeft_y u v, contractRight_x u v, contractRight_y u v⟩

private theorem contractRight_onX :
    (leftOverlap u).comp (contractRight u v) = leftOverlap (u * v) := by
  apply AlgHom.coe_ringHom_injective
  apply NodeTensor.coordinateRingHom_ext (u * v)
  · intro b
    change (leftOverlap u) (contractRight u v (algebraMap B (OriginalRing u v) b)) =
      (leftOverlap (u * v)) (algebraMap B (OriginalRing u v) b)
    rw [(contractRight u v).commutes, (leftOverlap u).commutes, (leftOverlap (u * v)).commutes]
  · change leftOverlap u (contractRight u v (x (u * v))) = leftOverlap (u * v) (x (u * v))
    rw [contractRight_x]
    simp [leftOverlap, NodeLaurent.xValue]
  · change leftOverlap u (contractRight u v (y (u * v))) = leftOverlap (u * v) (y (u * v))
    rw [contractRight_y, map_mul, (leftOverlap u).commutes]
    change LaurentPolynomial.C v * (NodeLaurent.coordinateMap B u false (y u)) =
      NodeLaurent.coordinateMap B (u * v) false (y (u * v))
    simp only [NodeLaurent.coordinateMap_mk, NodeLaurent.planeMap_outer,
      NodeLaurent.yValue, Bool.false_eq_true, ite_false]
    rw [← mul_assoc, ← map_mul, mul_comm v u]

private theorem rightOverlap_x (a : B) :
    rightOverlap a (x a) = LaurentPolynomial.C a * LaurentPolynomial.T 1 := by
  change Polynomial.aevalAeval (LaurentPolynomial.C a * LaurentPolynomial.T 1) (LaurentPolynomial.T (-1))
    (innerX B) = _
  exact Polynomial.aevalAeval_X _ _

private theorem rightOverlap_y (a : B) : rightOverlap a (y a) = LaurentPolynomial.T (-1) := by
  change Polynomial.aevalAeval (LaurentPolynomial.C a * LaurentPolynomial.T 1) (LaurentPolynomial.T (-1))
    (outerY B) = _
  exact Polynomial.aevalAeval_Y _ _

private theorem contractLeft_onY :
    (rightOverlap v).comp (contractLeft u v) = rightOverlap (u * v) := by
  apply AlgHom.coe_ringHom_injective
  apply NodeTensor.coordinateRingHom_ext (u * v)
  · intro b
    change (rightOverlap v) (contractLeft u v (algebraMap B (OriginalRing u v) b)) =
      (rightOverlap (u * v)) (algebraMap B (OriginalRing u v) b)
    rw [(contractLeft u v).commutes, (rightOverlap v).commutes, (rightOverlap (u * v)).commutes]
  · change rightOverlap v (contractLeft u v (x (u * v))) = rightOverlap (u * v) (x (u * v))
    rw [contractLeft_x, map_mul, (rightOverlap v).commutes]
    change LaurentPolynomial.C u * rightOverlap v (x v) = rightOverlap (u * v) (x (u * v))
    rw [rightOverlap_x, rightOverlap_x]
    rw [← mul_assoc, ← map_mul]
  · change rightOverlap v (contractLeft u v (y (u * v))) = rightOverlap (u * v) (y (u * v))
    rw [contractLeft_y, rightOverlap_y, rightOverlap_y]

/-- On the original x principal open, the right expansion chart has the same affine ring. -/
def rightContractionXLocalEquiv :
    BranchLocalization (u * v) false ≃ₐ[B] BranchLocalization u false :=
  (branchLocalizationIso (u * v) false).trans (branchLocalizationIso u false).symm

/-- On the original y principal open, the left expansion chart has the same affine ring. -/
def leftContractionYLocalEquiv :
    BranchLocalization (u * v) true ≃ₐ[B] BranchLocalization v true :=
  (branchLocalizationIso (u * v) true).trans (branchLocalizationIso v true).symm

/-- The x principal open comparison is the localization of the literal right contraction. -/
theorem rightContractionXLocalEquiv_map (a : OriginalRing u v) :
    rightContractionXLocalEquiv u v (algebraMap (OriginalRing u v) (BranchLocalization (u * v) false) a) =
      algebraMap (RightChart u) (BranchLocalization u false) (contractRight u v a) := by
  apply (branchLocalizationIso u false).injective
  rw [rightContractionXLocalEquiv, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply]
  change ((branchLocalizationIso (u * v) false).toAlgHom.comp
    (IsScalarTower.toAlgHom B (OriginalRing u v) _)) a =
    ((branchLocalizationIso u false).toAlgHom.comp
      (IsScalarTower.toAlgHom B (RightChart u) _)) (contractRight u v a)
  rw [branchLocalizationIso_toAlgHom_comp, branchLocalizationIso_toAlgHom_comp]
  exact AlgHom.congr_fun (contractRight_onX u v).symm a

/-- The y principal open comparison is the localization of the literal left contraction. -/
theorem leftContractionYLocalEquiv_map (a : OriginalRing u v) :
    leftContractionYLocalEquiv u v (algebraMap (OriginalRing u v) (BranchLocalization (u * v) true) a) =
      algebraMap (LeftChart v) (BranchLocalization v true) (contractLeft u v a) := by
  apply (branchLocalizationIso v true).injective
  rw [leftContractionYLocalEquiv, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply]
  change ((branchLocalizationIso (u * v) true).toAlgHom.comp
    (IsScalarTower.toAlgHom B (OriginalRing u v) _)) a =
    ((branchLocalizationIso v true).toAlgHom.comp
      (IsScalarTower.toAlgHom B (LeftChart v) _)) (contractLeft u v a)
  rw [branchLocalizationIso_toAlgHom_comp, branchLocalizationIso_toAlgHom_comp]
  exact AlgHom.congr_fun (contractLeft_onY u v).symm a

end WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
