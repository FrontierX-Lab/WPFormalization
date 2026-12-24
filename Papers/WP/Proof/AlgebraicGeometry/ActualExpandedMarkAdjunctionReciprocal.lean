import Papers.WP.Proof.AlgebraicGeometry.ActualExpandedMarkAdjunctionCotangent

/-! The reciprocal branch gives the same actual marked adjunction comparison with the correct sign. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000

open WP.Geometry.ConicNativeExt WP.Geometry.HypersurfaceExt
open scoped TensorProduct

namespace WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

variable {B : Type} [CommRing B]

private abbrev L := LaurentPolynomial B
private abbrev I := RingHom.ker (laurentMark B).toRingHom

/-- The genuine Laurent section vanishes at one in either branch coordinate. -/
def expandedMarkReciprocalCoordinate (n : ℤ) : I (B := B) :=
  ⟨LaurentPolynomial.T n - 1, by
    change laurentMark B (LaurentPolynomial.T n - 1) = 0
    rw [map_sub, map_one]
    change LaurentPolynomial.eval₂ (RingHom.id B) 1 (LaurentPolynomial.T n) - 1 = 0
    rw [LaurentPolynomial.eval₂_T, one_zpow]
    exact sub_self (1 : B)⟩

/-- In the actual conormal, the reciprocal Laurent coordinate has the
opposite class. The square term is exactly the product of both marked equations. -/
theorem expandedMarkLaurentConormal_reciprocal :
    (I (B := B)).toCotangent (expandedMarkReciprocalCoordinate (B := B) (-1)) =
      -(I (B := B)).toCotangent (expandedMarkReciprocalCoordinate (B := B) 1) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← map_add, Ideal.toCotangent_eq_zero]
  let x := expandedMarkReciprocalCoordinate (B := B) (-1)
  let y := expandedMarkReciprocalCoordinate (B := B) 1
  have hh : (LaurentPolynomial.T (-1) : L (B := B)) * LaurentPolynomial.T 1 = 1 := by
    rw [← LaurentPolynomial.T_add]
    rfl
  have hx : (x : L (B := B)) + (y : L (B := B)) = -((x : L (B := B)) * (y : L (B := B))) := by
    change LaurentPolynomial.T (-1) - 1 + (LaurentPolynomial.T 1 - 1) =
      -((LaurentPolynomial.T (-1) - 1) * (LaurentPolynomial.T 1 - 1))
    linear_combination hh
  change (x : L (B := B)) + (y : L (B := B)) ∈ (I (B := B)) ^ 2
  rw [hx]
  exact ((I (B := B)) ^ 2).neg_mem (by simpa only [pow_two] using Ideal.mul_mem_mul x.property y.property)

/-- The negative ordered ambient volume is identified with the genuine
reciprocal Laurent conormal generator of the same expanded marked point. -/
theorem expandedMark_oldAdjunctionFibreCotangentIso_reciprocal_generator (u v : B) :
    letI := expandedMark_originalAdjunctionCoefficientAlgebra u v
    letI := actualUniversalNodeNativeAdjunctionModule B (u * v)
    expandedMark_oldAdjunctionFibreCotangentIso u v ((1 : B) ⊗ₜ[NodeTensor.CoordinateRing B (u * v)]
      (-(connecting (ambientRing B) (zEquation B (u * v)) (topDifferentials B)
        (zEquation_regular B (u * v)) (volume B)))) =
      (I (B := B)).toCotangent (expandedMarkReciprocalCoordinate (B := B) (-1)) := by
  let : Algebra (NodeTensor.CoordinateRing B (u * v)) B := expandedMark_originalAdjunctionCoefficientAlgebra u v
  let : Module (NodeTensor.CoordinateRing B (u * v)) (actualUniversalNodeNativeAdjunction B (u * v)) :=
    actualUniversalNodeNativeAdjunctionModule B (u * v)
  rw [TensorProduct.tmul_neg, map_neg, expandedMark_oldAdjunctionFibreCotangentIso_generator,
    expandedMarkLaurentConormal_reciprocal]
  rfl

end WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
