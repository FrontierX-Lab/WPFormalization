import Papers.WP.Proof.AlgebraicGeometry.ActualNativeAdjunctionLaurentResidue
import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeCoefficientBaseChange

/-! The original two Laurent residues restrict consistently to the actual common open. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000

open KaehlerDifferential WP.Geometry.NodeAlgebra
open WP.Geometry.ConicNativeExt

namespace WP.AlgebraicGeometry.UniversalSmoothing

variable (R : Type) [CommRing R] (a : R) (b : Bool)

private abbrev L := LaurentPolynomial R
private abbrev O := NodeTensor.SmoothOverlap R a

private def overlapUnit : (O R a)ˣ :=
  if b then NodeTensor.nodeOverlapYUnit R a else NodeTensor.nodeOverlapXUnit R a

/-- Literal Laurent evaluation in the two invertible coordinates of the
common smooth open of the original node. -/
def actualNodeLaurentOverlapMap : L R →ₐ[R] O R a where
  __ := LaurentPolynomial.eval₂ (algebraMap R (O R a)) (overlapUnit R a b)
  commutes' r := LaurentPolynomial.eval₂_C _ _ r

private abbrev A := NodeTensor.CoordinateRing R a

private def originalToOverlap : A R a →+* O R a :=
  (inferInstance : Algebra (A R a) (O R a)).algebraMap

private abbrev x : A R a := Ideal.Quotient.mk (NodeTensor.equationIdeal R a) (innerX R)
private abbrev y : A R a := Ideal.Quotient.mk (NodeTensor.equationIdeal R a) (outerY R)

private theorem overlapX_read : (NodeTensor.nodeOverlapXUnit R a : O R a) = originalToOverlap R a (x R a) := by
  unfold NodeTensor.nodeOverlapXUnit
  exact IsUnit.unit_spec _

private theorem overlapY_read : (NodeTensor.nodeOverlapYUnit R a : O R a) = originalToOverlap R a (y R a) := by
  unfold NodeTensor.nodeOverlapYUnit
  exact IsUnit.unit_spec _

private theorem overlapXY_read :
    (NodeTensor.nodeOverlapXUnit R a : O R a) * (NodeTensor.nodeOverlapYUnit R a : O R a) =
      algebraMap R (O R a) a := by
  rw [overlapX_read, overlapY_read]
  calc
    _ = originalToOverlap R a (x R a * y R a) := ((originalToOverlap R a).map_mul _ _).symm
    _ = originalToOverlap R a (algebraMap R (A R a) a) :=
      congrArg (originalToOverlap R a) (NodeTensor.coordinate_relation R a)
    _ = _ := (IsScalarTower.algebraMap_apply R (A R a) (O R a) a).symm

/-- Both Laurent restrictions factor the original parameter localization
as actual maps on the coefficient ring and on the ordered coordinates. -/
theorem actualNodeLaurentOverlapMap_factor :
    (actualNodeLaurentOverlapMap R a b).toRingHom.comp (NodeLaurent.coordinateMap R a b).toRingHom =
      originalToOverlap R a := by
  apply NodeTensor.coordinateRingHom_ext (D := O R a) a
  · intro r
    rw [NodeTensor.coefficientHom_eq_algebraMap]
    change actualNodeLaurentOverlapMap R a b (NodeLaurent.coordinateMap R a b (algebraMap R (A R a) r)) = _
    rw [AlgHom.commutes, AlgHom.commutes]
    exact (IsScalarTower.algebraMap_apply R (A R a) (O R a) r)
  · change actualNodeLaurentOverlapMap R a b (NodeLaurent.coordinateMap R a b (x R a)) =
      originalToOverlap R a (x R a)
    rw [← overlapX_read, NodeLaurent.coordinateMap_mk, NodeLaurent.planeMap_inner]
    cases b
    · change LaurentPolynomial.eval₂ _ _ (LaurentPolynomial.T 1) = _
      rw [LaurentPolynomial.eval₂_T, zpow_one]
      rfl
    · change LaurentPolynomial.eval₂ _ _ (LaurentPolynomial.C a * LaurentPolynomial.T (-1)) = _
      rw [map_mul, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T, zpow_neg_one]
      change algebraMap R (O R a) a * ↑((NodeTensor.nodeOverlapYUnit R a)⁻¹) = _
      rw [← overlapXY_read, mul_assoc]
      simp
  · change actualNodeLaurentOverlapMap R a b (NodeLaurent.coordinateMap R a b (y R a)) =
      originalToOverlap R a (y R a)
    rw [← overlapY_read, NodeLaurent.coordinateMap_mk, NodeLaurent.planeMap_outer]
    cases b
    · change LaurentPolynomial.eval₂ _ _ (LaurentPolynomial.C a * LaurentPolynomial.T (-1)) = _
      rw [map_mul, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T, zpow_neg_one]
      change algebraMap R (O R a) a * ↑((NodeTensor.nodeOverlapXUnit R a)⁻¹) = _
      rw [← overlapXY_read, mul_comm (NodeTensor.nodeOverlapXUnit R a : O R a), mul_assoc]
      simp
    · change LaurentPolynomial.eval₂ _ _ (LaurentPolynomial.T 1) = _
      rw [LaurentPolynomial.eval₂_T, zpow_one]
      rfl

/-- The scalar structure supplied by the actual Laurent restriction. -/
@[instance_reducible] def actualNodeLaurentOverlapAlgebra : Algebra (L R) (O R a) :=
  (actualNodeLaurentOverlapMap R a b).toRingHom.toAlgebra

private theorem overlap_isScalarTower :
    letI := actualNodeLaurentOverlapAlgebra R a b
    IsScalarTower R (L R) (O R a) := by
  let : Algebra (L R) (O R a) := actualNodeLaurentOverlapAlgebra R a b
  exact IsScalarTower.of_algebraMap_eq fun r => (actualNodeLaurentOverlapMap R a b).commutes r |>.symm

/-- The actual Kähler restriction from the branch coordinate to the
parameter-inverted common smooth open. -/
def actualNodeLaurentOverlapDifferential :
    letI := actualNodeLaurentOverlapAlgebra R a b
    Ω[L R⁄R] →ₗ[L R] Ω[O R a⁄R] := by
  letI := actualNodeLaurentOverlapAlgebra R a b
  letI : IsScalarTower R (L R) (O R a) := overlap_isScalarTower R a b
  exact KaehlerDifferential.map R R (L R) (O R a)

/-- The Laurent logarithmic form restricts to the logarithmic differential
of the actual chosen branch coordinate. -/
theorem actualNodeLaurentOverlapDifferential_logarithmic :
    actualNodeLaurentOverlapDifferential R a b (logarithmicDifferential R) =
      (↑((overlapUnit R a b)⁻¹) : O R a) • D R (O R a) (overlapUnit R a b : O R a) := by
  let : Algebra (L R) (O R a) := actualNodeLaurentOverlapAlgebra R a b
  have h (d : ℤ) : algebraMap (L R) (O R a) (LaurentPolynomial.T d) = ((overlapUnit R a b) ^ d).val :=
    LaurentPolynomial.eval₂_T _ _ _
  rw [logarithmicDifferential, (actualNodeLaurentOverlapDifferential R a b).map_smul]
  change algebraMap (L R) (O R a) (LaurentPolynomial.T (-1)) •
    (actualNodeLaurentOverlapDifferential R a b (D R (L R) (LaurentPolynomial.T 1))) = _
  rw [actualNodeLaurentOverlapDifferential, KaehlerDifferential.map_D, h, h, zpow_neg_one, zpow_one]

/-- The residue generators from the two original smooth opens agree with
the adjunction sign after genuine Kähler restriction to their intersection. -/
theorem actualNodeLaurentOverlapDifferential_residue_agrees :
    actualNodeLaurentOverlapDifferential R a false (logarithmicDifferential R) =
      actualNodeLaurentOverlapDifferential R a true (-logarithmicDifferential R) := by
  rw [map_neg, actualNodeLaurentOverlapDifferential_logarithmic,
    actualNodeLaurentOverlapDifferential_logarithmic]
  exact NodeTensor.nodeOverlap_logDifferential_eq R a

end WP.AlgebraicGeometry.UniversalSmoothing
