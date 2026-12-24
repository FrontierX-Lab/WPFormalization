import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeIncidenceProjChartCoordinates
import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeRightIncidenceKernel

/-! The original affine incidence relations hold for the actual Proj chart fractions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open HomogeneousLocalization Polynomial WP.Geometry.NodeAlgebra
open scoped Polynomial.Bivariate WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

variable {B : Type*} [CommRing B] (u v : B)

local instance relationsOriginalRingCommRing : CommRing (OriginalRing u v) :=
  inferInstanceAs (CommRing (NodeTensor.CoordinateRing B (u * v)))

private abbrev A := OriginalRing u v
private abbrev Q := GradedIncidenceAlgebra u v
private abbrev x : A u v := nodeQuotient u v (innerX B)
private abbrev y : A u v := nodeQuotient u v (outerY B)
private abbrev U : A u v := nodeQuotient u v (Polynomial.C (Polynomial.C u))
private abbrev V : A u v := nodeQuotient u v (Polynomial.C (Polynomial.C v))

local instance relationsOneVariableCommRing : CommRing (Polynomial (A u v)) := Polynomial.commRing
local instance relationsBivariateCommRing : CommRing (A u v)[X][Y] := Polynomial.commRing
local instance relationsQuotientCommRing : CommRing (Q u v) := Ideal.Quotient.commRing (gradedIncidenceIdeal u v)

private abbrev variableClass (i : Fin 2) : Q u v := Ideal.Quotient.mk (gradedIncidenceIdeal u v) (MvPolynomial.X i)

private def bivariateRelation (a b : A u v) : (A u v)[X][Y] :=
  innerX (A u v) * C (C a) - outerY (A u v) * C (C b)

private theorem gradedCoordinateRelation (a b : A u v) (h : bivariateRelation u v a b ∈ incidenceIdeal u v) :
    algebraMap (A u v) (Q u v) a * variableClass u v 0 =
      algebraMap (A u v) (Q u v) b * variableClass u v 1 := by
  have hm := Ideal.mem_map_of_mem (Polynomial.Bivariate.equivMvPolynomial (A u v)).toRingHom h
  change (Polynomial.Bivariate.equivMvPolynomial (A u v)) (bivariateRelation u v a b) ∈
    gradedIncidenceIdeal u v at hm
  simp only [bivariateRelation, map_sub, map_mul, innerX, outerY,
    Polynomial.Bivariate.equivMvPolynomial_C_X, Polynomial.Bivariate.equivMvPolynomial_X,
    Polynomial.Bivariate.equivMvPolynomial_C_C] at hm
  have hz : Ideal.Quotient.mk (gradedIncidenceIdeal u v)
      (MvPolynomial.X 0 * MvPolynomial.C a - MvPolynomial.X 1 * MvPolynomial.C b) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hm
  rw [map_sub, map_mul, map_mul, sub_eq_zero] at hz
  change variableClass u v 0 * algebraMap (A u v) (Q u v) a =
    variableClass u v 1 * algebraMap (A u v) (Q u v) b at hz
  rw [mul_comm (algebraMap (A u v) (Q u v) a), mul_comm (algebraMap (A u v) (Q u v) b)]
  exact hz

private theorem normalizedRelation (i : Fin 2) (a b : A u v) (h : bivariateRelation u v a b ∈ incidenceIdeal u v) :
    incidenceProjChartCoefficients u v i a * incidenceProjChartRatio u v i 0 =
      incidenceProjChartCoefficients u v i b * incidenceProjChartRatio u v i 1 := by
  apply HomogeneousLocalization.val_injective
  simp only [HomogeneousLocalization.val_mul]
  change Localization.mk (algebraMap (A u v) (Q u v) a) 1 *
      Localization.mk (variableClass u v 0) ⟨variableClass u v i ^ 1, _⟩ =
    Localization.mk (algebraMap (A u v) (Q u v) b) 1 *
      Localization.mk (variableClass u v 1) ⟨variableClass u v i ^ 1, _⟩
  rw [Localization.mk_mul, Localization.mk_mul, gradedCoordinateRelation u v a b h]

private theorem ratio_self (i : Fin 2) : incidenceProjChartRatio u v i i = 1 := by
  apply HomogeneousLocalization.val_injective
  simp only [incidenceProjChartRatio, Away.val_mk, pow_one, HomogeneousLocalization.val_one]
  rw [Localization.mk_eq_mk']
  exact IsLocalization.mk'_self _ _

private theorem normalizedRelation_first (i : Fin 2) :
    incidenceProjChartCoefficients u v i (x u v) * incidenceProjChartRatio u v i 0 =
      incidenceProjChartCoefficients u v i (U u v) * incidenceProjChartRatio u v i 1 := by
  apply normalizedRelation
  change bivariateRelation u v (x u v) (U u v) ∈
    Ideal.span {bivariateRelation u v (x u v) (U u v), bivariateRelation u v (V u v) (y u v)}
  exact Ideal.subset_span (Set.mem_insert _ _)

private theorem normalizedRelation_second (i : Fin 2) :
    incidenceProjChartCoefficients u v i (V u v) * incidenceProjChartRatio u v i 0 =
      incidenceProjChartCoefficients u v i (y u v) * incidenceProjChartRatio u v i 1 := by
  apply normalizedRelation
  change bivariateRelation u v (V u v) (y u v) ∈
    Ideal.span {bivariateRelation u v (x u v) (U u v), bivariateRelation u v (V u v) (y u v)}
  exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))

/-- The exact original left affine equations vanish on the `S≠0` projective chart. -/
theorem leftIncidenceProjChart_kernel_le :
    RingHom.ker (leftIncidenceMap u v).toRingHom ≤ RingHom.ker (polynomialToIncidenceProjChart u v 0) := by
  rw [leftIncidenceMap_ker, leftIncidenceAffineIdeal_eq_span, Ideal.span_le]
  intro p hp
  have hx := normalizedRelation_first u v 0
  have hv := normalizedRelation_second u v 0
  rw [ratio_self, mul_one] at hx hv
  change polynomialToIncidenceProjChart u v 0 p = 0
  rcases hp with hp | hp
  · change p = C (x u v) - C (U u v) * Polynomial.X at hp
    rw [hp, map_sub, map_mul]
    change Polynomial.eval₂ (incidenceProjChartCoefficients u v 0) (incidenceProjChartRatio u v 0 1) (C (x u v)) -
      Polynomial.eval₂ (incidenceProjChartCoefficients u v 0) (incidenceProjChartRatio u v 0 1) (C (U u v)) *
        Polynomial.eval₂ (incidenceProjChartCoefficients u v 0) (incidenceProjChartRatio u v 0 1) Polynomial.X = 0
    rw [Polynomial.eval₂_C, Polynomial.eval₂_C, Polynomial.eval₂_X, hx, sub_self]
  · rw [Set.mem_singleton_iff] at hp
    change p = C (V u v) - C (y u v) * Polynomial.X at hp
    rw [hp, map_sub, map_mul]
    change Polynomial.eval₂ (incidenceProjChartCoefficients u v 0) (incidenceProjChartRatio u v 0 1) (C (V u v)) -
      Polynomial.eval₂ (incidenceProjChartCoefficients u v 0) (incidenceProjChartRatio u v 0 1) (C (y u v)) *
        Polynomial.eval₂ (incidenceProjChartCoefficients u v 0) (incidenceProjChartRatio u v 0 1) Polynomial.X = 0
    rw [Polynomial.eval₂_C, Polynomial.eval₂_C, Polynomial.eval₂_X, hv, sub_self]

/-- The exact original right affine equations vanish on the `T≠0` projective chart. -/
theorem rightIncidenceProjChart_kernel_le :
    RingHom.ker (rightIncidenceMap u v).toRingHom ≤ RingHom.ker (polynomialToIncidenceProjChart u v 1) := by
  rw [rightIncidenceMap_ker, rightIncidenceAffineIdeal_eq_span, Ideal.span_le]
  intro p hp
  have hx := normalizedRelation_first u v 1
  have hv := normalizedRelation_second u v 1
  rw [ratio_self, mul_one] at hx hv
  change polynomialToIncidenceProjChart u v 1 p = 0
  rcases hp with hp | hp
  · change p = C (U u v) - C (x u v) * Polynomial.X at hp
    rw [hp, map_sub, map_mul]
    change Polynomial.eval₂ (incidenceProjChartCoefficients u v 1) (incidenceProjChartRatio u v 1 0) (C (U u v)) -
      Polynomial.eval₂ (incidenceProjChartCoefficients u v 1) (incidenceProjChartRatio u v 1 0) (C (x u v)) *
        Polynomial.eval₂ (incidenceProjChartCoefficients u v 1) (incidenceProjChartRatio u v 1 0) Polynomial.X = 0
    rw [Polynomial.eval₂_C, Polynomial.eval₂_C, Polynomial.eval₂_X, hx, sub_self]
  · rw [Set.mem_singleton_iff] at hp
    change p = C (y u v) - C (V u v) * Polynomial.X at hp
    rw [hp, map_sub, map_mul]
    change Polynomial.eval₂ (incidenceProjChartCoefficients u v 1) (incidenceProjChartRatio u v 1 0) (C (y u v)) -
      Polynomial.eval₂ (incidenceProjChartCoefficients u v 1) (incidenceProjChartRatio u v 1 0) (C (V u v)) *
        Polynomial.eval₂ (incidenceProjChartCoefficients u v 1) (incidenceProjChartRatio u v 1 0) Polynomial.X = 0
    rw [Polynomial.eval₂_C, Polynomial.eval₂_C, Polynomial.eval₂_X, hv, sub_self]

end WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
