import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeIncidenceProjAffineCharts
import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeExpansionOverlapBaseChange

/-! The standard incidence Proj charts restrict to the same actual Laurent overlap. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory HomogeneousLocalization Polynomial
open scoped WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

variable {B : Type*} [CommRing B] (u v : B)

local instance projectiveOverlapOriginalRingCommRing : CommRing (OriginalRing u v) :=
  inferInstanceAs (CommRing (NodeTensor.CoordinateRing B (u * v)))

private abbrev A := OriginalRing u v
private abbrev Q := GradedIncidenceAlgebra u v
private abbrev G := gradedIncidenceGrading u v
private abbrev x (i : Fin 2) : Q u v := Ideal.Quotient.mk (gradedIncidenceIdeal u v) (MvPolynomial.X i)
private abbrev s := x u v 0
private abbrev t := x u v 1
private abbrev st := s u v * t u v

local instance projectiveOverlapQuotientCommRing : CommRing (Q u v) :=
  Ideal.Quotient.commRing (gradedIncidenceIdeal u v)

private theorem sDegree : s u v ∈ G u v 1 := gradedIncidence_variable_degreeOne u v 0
private theorem tDegree : t u v ∈ G u v 1 := gradedIncidence_variable_degreeOne u v 1
private theorem stDegree : st u v ∈ G u v 2 := SetLike.mul_mem_graded (sDegree u v) (tDegree u v)

private abbrev ProjectiveOverlap := Away (G u v) (st u v)

private def leftRestriction : IncidenceProjChartRing u v 0 →+* ProjectiveOverlap u v :=
  awayMap (G u v) (tDegree u v) (show st u v = s u v * t u v from rfl)

private def rightRestriction : IncidenceProjChartRing u v 1 →+* ProjectiveOverlap u v :=
  awayMap (G u v) (sDegree u v) (show st u v = t u v * s u v from mul_comm _ _)

private def overlapEvaluation : Q u v →+* LaurentPolynomial B :=
  (leftOverlap v).toRingHom.comp (leftIncidenceProjectiveEvaluation u v)

private theorem overlapEvaluation_s : overlapEvaluation u v (s u v) = 1 := by
  change leftOverlap v (leftIncidenceProjectiveEvaluation u v (s u v)) = 1
  rw [leftIncidenceProjectiveEvaluation_first, map_one]

private theorem overlapEvaluation_t : overlapEvaluation u v (t u v) = LaurentPolynomial.T 1 := by
  change leftOverlap v (leftIncidenceProjectiveEvaluation u v (t u v)) = _
  rw [leftIncidenceProjectiveEvaluation_second]
  exact overlapMap_branchValue v false

private theorem overlapEvaluation_st : overlapEvaluation u v (st u v) = LaurentPolynomial.T 1 := by
  rw [map_mul, overlapEvaluation_s, overlapEvaluation_t, one_mul]

private theorem overlapEvaluation_coeff (a : A u v) :
    overlapEvaluation u v (algebraMap (A u v) (Q u v) a) = leftOverlap v (contractLeft u v a) := by
  change leftOverlap v (leftIncidenceProjectiveEvaluation u v (algebraMap (A u v) (Q u v) a)) = _
  rw [leftIncidenceProjectiveEvaluation_coefficients]

private theorem overlapEvaluation_inv : overlapEvaluation u v (st u v) * LaurentPolynomial.T (-1) = 1 := by
  rw [overlapEvaluation_st, ← LaurentPolynomial.T_add]
  rfl

private def fromProjectiveOverlap : ProjectiveOverlap u v →+* LaurentPolynomial B :=
  (Localization.awayLift (overlapEvaluation u v) (st u v)
    (isUnit_iff_exists_inv.mpr ⟨LaurentPolynomial.T (-1), overlapEvaluation_inv u v⟩)).comp
      (algebraMap (ProjectiveOverlap u v) (Localization.Away (st u v)))

private theorem fromProjectiveOverlap_mk (n : ℕ) (r : Q u v) (hr : r ∈ G u v (n • (2 : ℕ))) :
    fromProjectiveOverlap u v (Away.mk (G u v) (stDegree u v) n r hr) =
      overlapEvaluation u v r * LaurentPolynomial.T (-1) ^ n := by
  change Localization.awayLift (overlapEvaluation u v) (st u v)
    (isUnit_iff_exists_inv.mpr ⟨LaurentPolynomial.T (-1), overlapEvaluation_inv u v⟩)
      (Localization.mk r ⟨st u v ^ n, n, rfl⟩) = _
  exact Localization.awayLift_mk (overlapEvaluation u v) (st u v) r _ (overlapEvaluation_inv u v) n

private theorem leftRestriction_coeff (a : A u v) :
    fromProjectiveOverlap u v (leftRestriction u v (incidenceProjChartCoefficients u v 0 a)) =
      leftOverlap v (contractLeft u v a) := by
  change fromProjectiveOverlap u v (awayMap (G u v) (tDegree u v) (show st u v = s u v * t u v from rfl)
    (fromZeroRingHom (G u v) (Submonoid.powers (s u v)) (algebraMap (A u v) (G u v 0) a))) = _
  rw [awayMap_fromZeroRingHom]
  change fromProjectiveOverlap u v (Away.mk (G u v) (stDegree u v) 0 (algebraMap (A u v) (Q u v) a)
    (SetLike.algebraMap_mem_graded (G u v) a)) = _
  rw [fromProjectiveOverlap_mk, pow_zero, mul_one, overlapEvaluation_coeff]

private theorem rightRestriction_coeff (a : A u v) :
    fromProjectiveOverlap u v (rightRestriction u v (incidenceProjChartCoefficients u v 1 a)) =
      rightOverlap u (contractRight u v a) := by
  change fromProjectiveOverlap u v (awayMap (G u v) (sDegree u v) (show st u v = t u v * s u v from mul_comm _ _)
    (fromZeroRingHom (G u v) (Submonoid.powers (t u v)) (algebraMap (A u v) (G u v 0) a))) = _
  rw [awayMap_fromZeroRingHom]
  change fromProjectiveOverlap u v (Away.mk (G u v) (stDegree u v) 0 (algebraMap (A u v) (Q u v) a)
    (SetLike.algebraMap_mem_graded (G u v) a)) = _
  rw [fromProjectiveOverlap_mk, pow_zero, mul_one, overlapEvaluation_coeff]
  exact AlgHom.congr_fun (contract_agrees_on_overlap u v) a

private theorem leftRestriction_ratio :
    fromProjectiveOverlap u v (leftRestriction u v (incidenceProjChartRatio u v 0 1)) = LaurentPolynomial.T 1 := by
  change fromProjectiveOverlap u v (awayMap (G u v) (tDegree u v) (show st u v = s u v * t u v from rfl)
    (Away.mk (G u v) (sDegree u v) 1 (t u v) _)) = _
  rw [awayMap_mk, fromProjectiveOverlap_mk]
  simp only [map_mul, overlapEvaluation_t, pow_one]
  rw [mul_assoc, ← LaurentPolynomial.T_add (1) (-1)]
  simp

private theorem rightRestriction_ratio :
    fromProjectiveOverlap u v (rightRestriction u v (incidenceProjChartRatio u v 1 0)) = LaurentPolynomial.T (-1) := by
  change fromProjectiveOverlap u v (awayMap (G u v) (sDegree u v) (show st u v = t u v * s u v from mul_comm _ _)
    (Away.mk (G u v) (tDegree u v) 1 (s u v) _)) = _
  rw [awayMap_mk, fromProjectiveOverlap_mk]
  simp only [map_mul, overlapEvaluation_s, pow_one, one_mul]

private theorem leftRestriction_evaluation :
    (fromProjectiveOverlap u v).comp (leftRestriction u v) =
      (leftOverlap v).toRingHom.comp (leftIncidenceProjChartEvaluation u v) := by
  apply RingHom.ext
  intro z
  obtain ⟨p, rfl⟩ := polynomialToIncidenceProjChart_surjective u v 0 z
  suffices ((fromProjectiveOverlap u v).comp (leftRestriction u v)).comp (polynomialToIncidenceProjChart u v 0) =
      ((leftOverlap v).toRingHom.comp (leftIncidenceProjChartEvaluation u v)).comp (polynomialToIncidenceProjChart u v 0) by
    exact RingHom.congr_fun this p
  apply Polynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, polynomialToIncidenceProjChart, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    rw [leftRestriction_coeff, leftIncidenceProjChart_coefficients]
    rfl
  · simp only [RingHom.comp_apply, polynomialToIncidenceProjChart, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    change fromProjectiveOverlap u v (leftRestriction u v (incidenceProjChartRatio u v 0 1)) =
      leftOverlap v (leftIncidenceProjChartEvaluation u v (incidenceProjChartRatio u v 0 1))
    have h : leftIncidenceProjChartEvaluation u v (incidenceProjChartRatio u v 0 1) = branchCoordinate v false :=
      leftIncidenceProjChart_ratio u v
    rw [leftRestriction_ratio, h]
    exact (overlapMap_branchValue v false).symm

private theorem rightRestriction_evaluation :
    (fromProjectiveOverlap u v).comp (rightRestriction u v) =
      (rightOverlap u).toRingHom.comp (rightIncidenceProjChartEvaluation u v) := by
  apply RingHom.ext
  intro z
  obtain ⟨p, rfl⟩ := polynomialToIncidenceProjChart_surjective u v 1 z
  suffices ((fromProjectiveOverlap u v).comp (rightRestriction u v)).comp (polynomialToIncidenceProjChart u v 1) =
      ((rightOverlap u).toRingHom.comp (rightIncidenceProjChartEvaluation u v)).comp (polynomialToIncidenceProjChart u v 1) by
    exact RingHom.congr_fun this p
  apply Polynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, polynomialToIncidenceProjChart, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    rw [rightRestriction_coeff, rightIncidenceProjChart_coefficients]
    rfl
  · simp only [RingHom.comp_apply, polynomialToIncidenceProjChart, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    change fromProjectiveOverlap u v (rightRestriction u v (incidenceProjChartRatio u v 1 0)) =
      rightOverlap u (rightIncidenceProjChartEvaluation u v (incidenceProjChartRatio u v 1 0))
    have h : rightIncidenceProjChartEvaluation u v (incidenceProjChartRatio u v 1 0) = branchCoordinate u true :=
      rightIncidenceProjChart_ratio u v
    rw [rightRestriction_ratio, h]
    exact (overlapMap_branchValue u true).symm

/-- The original left expansion chart maps into its actual open in the incidence Proj. -/
def leftIncidenceProjChartInclusion :
    Spec (CommRingCat.of (NodeTensor.CoordinateRing B v)) ⟶ markedNodeIncidenceProj u v :=
  Spec.map (CommRingCat.ofHom (leftIncidenceProjChartEvaluation u v)) ≫
    Proj.awayι (G u v) (s u v) (sDegree u v) Nat.zero_lt_one

/-- The original right expansion chart maps into its actual open in the incidence Proj. -/
def rightIncidenceProjChartInclusion :
    Spec (CommRingCat.of (NodeTensor.CoordinateRing B u)) ⟶ markedNodeIncidenceProj u v :=
  Spec.map (CommRingCat.ofHom (rightIncidenceProjChartEvaluation u v)) ≫
    Proj.awayι (G u v) (t u v) (tDegree u v) Nat.zero_lt_one

set_option maxHeartbeats 550000 in
/-- The two original chart maps agree on the literal Laurent gluing scheme. -/
theorem incidenceProjChartInclusions_overlap :
    overlapToNodalChart v false ≫ leftIncidenceProjChartInclusion u v =
      overlapToNodalChart u true ≫ rightIncidenceProjChartInclusion u v := by
  simp only [overlapToNodalChart, leftIncidenceProjChartInclusion, rightIncidenceProjChartInclusion, overlapMap,
    Bool.false_eq_true, ite_false, ite_true, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rw [← leftRestriction_evaluation, ← rightRestriction_evaluation]
  simp only [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, leftRestriction, rightRestriction]
  rw [Proj.SpecMap_awayMap_awayι (G u v) (sDegree u v) Nat.zero_lt_one (tDegree u v) rfl,
    Proj.SpecMap_awayMap_awayι (G u v) (tDegree u v) Nat.zero_lt_one (sDegree u v) (mul_comm _ _)]

end WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
