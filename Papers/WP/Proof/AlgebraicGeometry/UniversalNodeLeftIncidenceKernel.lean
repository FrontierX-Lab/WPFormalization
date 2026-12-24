import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeExpansionIncidence
import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeIncidenceSymmetricAlgebra
import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeCoefficientBaseChange

/-! The exact affine kernel on the `S=1` chart of the actual marked-node incidence algebra. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Polynomial WP.Geometry.NodeAlgebra
open scoped Polynomial.Bivariate

namespace WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

open NodeTensor

variable {B : Type*} [CommRing B] (u v : B)

local instance affineOriginalRingCommRing : CommRing (OriginalRing u v) :=
  inferInstanceAs (CommRing (CoordinateRing B (u * v)))

private abbrev A := OriginalRing u v
private abbrev P := Polynomial (A u v)
private abbrev x : A u v := Ideal.Quotient.mk (equationIdeal B (u * v)) (innerX B)
private abbrev y : A u v := Ideal.Quotient.mk (equationIdeal B (u * v)) (outerY B)
private abbrev U : A u v := coefficientHom (u * v) u
private abbrev V : A u v := coefficientHom (u * v) v

private abbrev leftX : LeftChart v := Ideal.Quotient.mk (equationIdeal B v) (innerX B)
private abbrev leftY : LeftChart v := Ideal.Quotient.mk (equationIdeal B v) (outerY B)

/-- The `S=1` incidence map on the actual two-variable coordinate ring. -/
def leftIncidenceDehomogenization : (A u v)[X][Y] →ₐ[A u v] P u v :=
  Polynomial.aevalAeval 1 Polynomial.X

/-- The dehomogenized ideal comes from the same two incidence relations of the actual dual. -/
def leftIncidenceAffineIdeal : Ideal (P u v) :=
  (incidenceIdeal u v).map (leftIncidenceDehomogenization u v).toRingHom

/-- The two equations on the original `S=1` affine chart. -/
theorem leftIncidenceAffineIdeal_eq_span :
    leftIncidenceAffineIdeal u v =
      Ideal.span {Polynomial.C (x u v) - Polynomial.C (U u v) * Polynomial.X,
        Polynomial.C (V u v) - Polynomial.C (y u v) * Polynomial.X} := by
  change Ideal.map (leftIncidenceDehomogenization u v).toRingHom
    (Ideal.span {
      innerX (A u v) * Polynomial.C (Polynomial.C (x u v)) - outerY (A u v) * Polynomial.C (Polynomial.C (U u v)),
      innerX (A u v) * Polynomial.C (Polynomial.C (V u v)) - outerY (A u v) * Polynomial.C (Polynomial.C (y u v))}) = _
  rw [Ideal.map_span, Set.image_pair]
  change Ideal.span {
    leftIncidenceDehomogenization u v
      (innerX (A u v) * Polynomial.C (Polynomial.C (x u v)) - outerY (A u v) * Polynomial.C (Polynomial.C (U u v))),
    leftIncidenceDehomogenization u v
      (innerX (A u v) * Polynomial.C (Polynomial.C (V u v)) - outerY (A u v) * Polynomial.C (Polynomial.C (y u v)))} = _
  simp only [leftIncidenceDehomogenization, map_sub, map_mul, innerX, outerY,
    Polynomial.aevalAeval_Y, Polynomial.aevalAeval_C, Polynomial.aeval_X, Polynomial.aeval_C,
    Polynomial.algebraMap_eq, one_mul]
  rw [mul_comm Polynomial.X (Polynomial.C (U u v)), mul_comm Polynomial.X (Polynomial.C (y u v))]

private theorem leftIncidence_x : leftIncidenceMap u v (Polynomial.C (x u v)) = coefficientHom v u * leftX v := by
  rw [leftIncidenceMap_C]
  change Polynomial.aevalAeval (coefficientHom v u * leftX v) (leftY v) (innerX B) = _
  exact Polynomial.aevalAeval_X _ _

private theorem leftIncidence_y : leftIncidenceMap u v (Polynomial.C (y u v)) = leftY v := by
  rw [leftIncidenceMap_C]
  change Polynomial.aevalAeval (coefficientHom v u * leftX v) (leftY v) (outerY B) = _
  exact Polynomial.aevalAeval_Y _ _

private theorem leftIncidence_X : leftIncidenceMap u v Polynomial.X = leftX v :=
  leftIncidenceMap_X u v

private theorem leftIncidence_C_coeff (b : B) :
    leftIncidenceMap u v (Polynomial.C (coefficientHom (u * v) b)) = coefficientHom v b := by
  rw [leftIncidenceMap_C]
  exact (contractLeft u v).commutes b

private abbrev Q := P u v ⧸ leftIncidenceAffineIdeal u v
private abbrev proj := Ideal.Quotient.mk (leftIncidenceAffineIdeal u v)

private theorem qRelation_one :
    proj u v (Polynomial.C (x u v)) = proj u v (Polynomial.C (U u v)) * proj u v Polynomial.X := by
  have h := (Ideal.Quotient.eq_zero_iff_mem (I := leftIncidenceAffineIdeal u v)).mpr (by
    rw [leftIncidenceAffineIdeal_eq_span]
    exact Ideal.subset_span (Set.mem_insert _ _))
  simpa only [map_sub, map_mul, sub_eq_zero] using h

private theorem qRelation_two :
    proj u v (Polynomial.C (V u v)) = proj u v (Polynomial.C (y u v)) * proj u v Polynomial.X := by
  have h := (Ideal.Quotient.eq_zero_iff_mem (I := leftIncidenceAffineIdeal u v)).mpr (by
    rw [leftIncidenceAffineIdeal_eq_span]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  simpa only [map_sub, map_mul, sub_eq_zero] using h

private def leftChartToAffineQuotient : LeftChart v →ₐ[B] Q u v :=
  Ideal.Quotient.liftₐ (equationIdeal B v)
    (Polynomial.aevalAeval (proj u v Polynomial.X) (proj u v (Polynomial.C (y u v)))) (by
      change equationIdeal B v ≤ RingHom.ker
        (Polynomial.aevalAeval (proj u v Polynomial.X) (proj u v (Polynomial.C (y u v))) :
          B[X][Y] →ₐ[B] Q u v).toRingHom
      rw [equationIdeal, Ideal.span_le]
      rintro _ ⟨rfl⟩
      change (Polynomial.aevalAeval (proj u v Polynomial.X) (proj u v (Polynomial.C (y u v))) :
        B[X][Y] →ₐ[B] Q u v) (equation B v) = 0
      rw [equation, map_sub, map_mul, innerX, outerY, Polynomial.aevalAeval_X, Polynomial.aevalAeval_Y]
      rw [Polynomial.aevalAeval_C, Polynomial.aeval_C]
      change proj u v Polynomial.X * proj u v (Polynomial.C (y u v)) - proj u v (Polynomial.C (V u v)) = 0
      apply sub_eq_zero.mpr
      calc
        _ = proj u v (Polynomial.C (y u v)) * proj u v Polynomial.X :=
          mul_comm (proj u v Polynomial.X) (proj u v (Polynomial.C (y u v)))
        _ = _ := (qRelation_two u v).symm)

private theorem leftChartToAffineQuotient_x :
    leftChartToAffineQuotient u v (leftX v) = proj u v Polynomial.X := Polynomial.aevalAeval_X _ _

private theorem leftChartToAffineQuotient_y :
    leftChartToAffineQuotient u v (leftY v) = proj u v (Polynomial.C (y u v)) := Polynomial.aevalAeval_Y _ _

private theorem leftChartToAffineQuotient_comp :
    (leftChartToAffineQuotient u v).toRingHom.comp (leftIncidenceMap u v).toRingHom = proj u v := by
  apply Polynomial.ringHom_ext'
  · apply coordinateRingHom_ext (D := Q u v) (u * v)
    · intro b
      change leftChartToAffineQuotient u v (leftIncidenceMap u v (Polynomial.C (coefficientHom (u * v) b))) = _
      rw [leftIncidence_C_coeff]
      exact (leftChartToAffineQuotient u v).commutes b
    · change leftChartToAffineQuotient u v (leftIncidenceMap u v (Polynomial.C (x u v))) = _
      rw [leftIncidence_x, map_mul, leftChartToAffineQuotient_x]
      rw [coefficientHom_eq_algebraMap, AlgHom.commutes]
      change proj u v (Polynomial.C (U u v)) * proj u v Polynomial.X = proj u v (Polynomial.C (x u v))
      exact (qRelation_one u v).symm
    · change leftChartToAffineQuotient u v (leftIncidenceMap u v (Polynomial.C (y u v))) = _
      rw [leftIncidence_y, leftChartToAffineQuotient_y]
      rfl
  · change leftChartToAffineQuotient u v (leftIncidenceMap u v Polynomial.X) = proj u v Polynomial.X
    rw [leftIncidence_X, leftChartToAffineQuotient_x]

/-- The original left affine incidence map has exactly the dehomogenized incidence kernel. -/
theorem leftIncidenceMap_ker :
    RingHom.ker (leftIncidenceMap u v).toRingHom = leftIncidenceAffineIdeal u v := by
  apply le_antisymm
  · intro p hp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change proj u v p = 0
    rw [← leftChartToAffineQuotient_comp, RingHom.comp_apply, RingHom.mem_ker.mp hp, map_zero]
  · rw [leftIncidenceAffineIdeal_eq_span, Ideal.span_le]
    rintro p (hp | hp)
    · rw [hp]
      change leftIncidenceMap u v (Polynomial.C (x u v) - Polynomial.C (U u v) * Polynomial.X) = 0
      rw [map_sub, map_mul, leftIncidence_x, leftIncidence_C_coeff, leftIncidence_X, sub_self]
    · rw [Set.mem_singleton_iff] at hp
      rw [hp]
      change leftIncidenceMap u v (Polynomial.C (V u v) - Polynomial.C (y u v) * Polynomial.X) = 0
      rw [map_sub, map_mul, leftIncidence_C_coeff, leftIncidence_y, leftIncidence_X, mul_comm (leftY v),
        coordinate_relation B v, coefficientHom_eq_algebraMap, sub_self]

end WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
