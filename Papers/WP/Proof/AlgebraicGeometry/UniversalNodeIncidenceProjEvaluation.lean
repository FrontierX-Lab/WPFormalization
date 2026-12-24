import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeIncidenceProjChartCoordinates
import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeRightIncidenceKernel

/-! The literal dehomogenizations from the two standard opens to the actual expansion charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory HomogeneousLocalization Polynomial WP.Geometry.NodeAlgebra
open scoped Polynomial.Bivariate WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

variable {B : Type*} [CommRing B] (u v : B)

local instance evaluationOriginalRingCommRing : CommRing (OriginalRing u v) :=
  inferInstanceAs (CommRing (NodeTensor.CoordinateRing B (u * v)))

private abbrev A := OriginalRing u v
private abbrev P := Polynomial (A u v)
private abbrev P₂ := (A u v)[X][Y]
private abbrev Q := GradedIncidenceAlgebra u v

local instance evaluationOneVariableCommRing : CommRing (P u v) := Polynomial.commRing
local instance evaluationBivariateCommRing : CommRing (P₂ u v) := Polynomial.commRing
local instance evaluationGradedQuotientCommRing : CommRing (Q u v) :=
  Ideal.Quotient.commRing (gradedIncidenceIdeal u v)

local instance evaluationNodeQuotientCommRing (a : B) : CommRing (NodeTensor.CoordinateRing B a) :=
  Ideal.Quotient.commRing (NodeTensor.equationIdeal B a)

private def E : P₂ u v ≃ₐ[A u v] GradedIncidenceAmbient u v :=
  Polynomial.Bivariate.equivMvPolynomial (A u v)

private def dehomogeneousQuotient {R : Type*} [CommRing R] (d : P₂ u v →+* P u v) (f : P u v →+* R)
    (h : (incidenceIdeal u v).map d ≤ RingHom.ker f) : Q u v →+* R :=
  Ideal.Quotient.lift (gradedIncidenceIdeal u v) (f.comp (d.comp (E u v).symm.toRingHom)) (by
    have hh : gradedIncidenceIdeal u v ≤ RingHom.ker (f.comp (d.comp (E u v).symm.toRingHom)) := by
      change (incidenceIdeal u v).map (E u v).toRingHom ≤ _
      rw [Ideal.map_le_iff_le_comap]
      intro p hp
      change f (d ((E u v).symm ((E u v) p))) = 0
      rw [AlgEquiv.symm_apply_apply]
      exact RingHom.mem_ker.mp (h (Ideal.mem_map_of_mem d hp))
    intro q hq
    exact RingHom.mem_ker.mp (hh hq))

set_option maxHeartbeats 1000000 in
/-- Dehomogenization at `S=1` evaluates in the original left expansion chart. -/
def leftIncidenceProjectiveEvaluation : Q u v →+* NodeTensor.CoordinateRing B v := by
  let d : P₂ u v →+* P u v := (leftIncidenceDehomogenization u v).toRingHom
  let f : P u v →+* LeftChart v := (leftIncidenceMap u v).toRingHom
  have h : (incidenceIdeal u v).map d ≤ RingHom.ker f := by
    change leftIncidenceAffineIdeal u v ≤ RingHom.ker (leftIncidenceMap u v).toRingHom
    exact (leftIncidenceMap_ker u v).symm.le
  exact dehomogeneousQuotient u v d f h

set_option maxHeartbeats 1000000 in
/-- Dehomogenization at `T=1` evaluates in the original right expansion chart. -/
def rightIncidenceProjectiveEvaluation : Q u v →+* NodeTensor.CoordinateRing B u := by
  let d : P₂ u v →+* P u v := (rightIncidenceDehomogenization u v).toRingHom
  let f : P u v →+* RightChart u := (rightIncidenceMap u v).toRingHom
  have h : (incidenceIdeal u v).map d ≤ RingHom.ker f := by
    change rightIncidenceAffineIdeal u v ≤ RingHom.ker (rightIncidenceMap u v).toRingHom
    exact (rightIncidenceMap_ker u v).symm.le
  exact dehomogeneousQuotient u v d f h

private abbrev variableClass (i : Fin 2) : Q u v := Ideal.Quotient.mk (gradedIncidenceIdeal u v) (MvPolynomial.X i)

private theorem leftEvaluation_s : leftIncidenceProjectiveEvaluation u v (variableClass u v 0) = 1 := by
  change leftIncidenceMap u v (leftIncidenceDehomogenization u v ((E u v).symm (MvPolynomial.X 0))) = 1
  rw [show (E u v).symm (MvPolynomial.X 0) = Polynomial.C Polynomial.X from
    Polynomial.Bivariate.equivMvPolynomial_symm_X_0,
    show leftIncidenceDehomogenization u v (Polynomial.C Polynomial.X) = 1 from Polynomial.aevalAeval_X _ _, map_one]

private theorem rightEvaluation_t : rightIncidenceProjectiveEvaluation u v (variableClass u v 1) = 1 := by
  change rightIncidenceMap u v (rightIncidenceDehomogenization u v ((E u v).symm (MvPolynomial.X 1))) = 1
  rw [show (E u v).symm (MvPolynomial.X 1) = Polynomial.X from
    Polynomial.Bivariate.equivMvPolynomial_symm_X_1,
    show rightIncidenceDehomogenization u v Polynomial.X = 1 from Polynomial.aevalAeval_Y _ _, map_one]

private theorem leftEvaluation_t :
    leftIncidenceProjectiveEvaluation u v (variableClass u v 1) = branchCoordinate v false := by
  change leftIncidenceMap u v (leftIncidenceDehomogenization u v ((E u v).symm (MvPolynomial.X 1))) = _
  rw [show (E u v).symm (MvPolynomial.X 1) = Polynomial.X from
    Polynomial.Bivariate.equivMvPolynomial_symm_X_1,
    show leftIncidenceDehomogenization u v Polynomial.X = Polynomial.X from Polynomial.aevalAeval_Y _ _]
  exact leftIncidenceMap_X u v

private theorem rightEvaluation_s :
    rightIncidenceProjectiveEvaluation u v (variableClass u v 0) = branchCoordinate u true := by
  change rightIncidenceMap u v (rightIncidenceDehomogenization u v ((E u v).symm (MvPolynomial.X 0))) = _
  rw [show (E u v).symm (MvPolynomial.X 0) = Polynomial.C Polynomial.X from
    Polynomial.Bivariate.equivMvPolynomial_symm_X_0,
    show rightIncidenceDehomogenization u v (Polynomial.C Polynomial.X) = Polynomial.X from
      Polynomial.aevalAeval_X _ _]
  exact rightIncidenceMap_X u v

/-- Left dehomogenization sends the chosen denominator to one. -/
theorem leftIncidenceProjectiveEvaluation_first :
    leftIncidenceProjectiveEvaluation u v (variableClass u v 0) = 1 := leftEvaluation_s u v

/-- Left dehomogenization retains the actual opposite coordinate. -/
theorem leftIncidenceProjectiveEvaluation_second :
    leftIncidenceProjectiveEvaluation u v (variableClass u v 1) = branchCoordinate v false := leftEvaluation_t u v

private def chartValue (i : Fin 2) : IncidenceProjChartRing u v i →+* Localization.Away (variableClass u v i) := by
  change HomogeneousLocalization (gradedIncidenceGrading u v) (Submonoid.powers (variableClass u v i)) →+*
    Localization.Away (variableClass u v i)
  exact algebraMap _ _

/-- The degree-zero localization on `S≠0` maps to the actual left expansion chart. -/
def leftIncidenceProjChartEvaluation : IncidenceProjChartRing u v 0 →+* NodeTensor.CoordinateRing B v :=
  (Localization.awayLift (leftIncidenceProjectiveEvaluation u v) (variableClass u v 0)
    (by rw [leftEvaluation_s]; exact isUnit_one)).comp (chartValue u v 0)

/-- The degree-zero localization on `T≠0` maps to the actual right expansion chart. -/
def rightIncidenceProjChartEvaluation : IncidenceProjChartRing u v 1 →+* NodeTensor.CoordinateRing B u :=
  (Localization.awayLift (rightIncidenceProjectiveEvaluation u v) (variableClass u v 1)
    (by rw [rightEvaluation_t]; exact isUnit_one)).comp (chartValue u v 1)

private theorem leftChartEvaluation_mk (n : ℕ) (z : Q u v) (hz : z ∈ gradedIncidenceGrading u v (n • (1 : ℕ))) :
    leftIncidenceProjChartEvaluation u v
      (Away.mk (gradedIncidenceGrading u v) (gradedIncidence_variable_degreeOne u v 0) n z hz) =
        leftIncidenceProjectiveEvaluation u v z := by
  let f := leftIncidenceProjectiveEvaluation u v
  let a := variableClass u v 0
  have ha : f a = 1 := leftEvaluation_s u v
  have hunit : IsUnit (f a) := by rw [ha]; exact isUnit_one
  change Localization.awayLift f a hunit (Localization.mk z ⟨a ^ n, n, rfl⟩) = f z
  have h : f a * 1 = 1 := by rw [mul_one, ha]
  simpa only [one_pow, mul_one] using Localization.awayLift_mk f a z 1 h n

private theorem rightChartEvaluation_mk (n : ℕ) (z : Q u v) (hz : z ∈ gradedIncidenceGrading u v (n • (1 : ℕ))) :
    rightIncidenceProjChartEvaluation u v
      (Away.mk (gradedIncidenceGrading u v) (gradedIncidence_variable_degreeOne u v 1) n z hz) =
        rightIncidenceProjectiveEvaluation u v z := by
  let f := rightIncidenceProjectiveEvaluation u v
  let a := variableClass u v 1
  have ha : f a = 1 := rightEvaluation_t u v
  have hunit : IsUnit (f a) := by rw [ha]; exact isUnit_one
  change Localization.awayLift f a hunit (Localization.mk z ⟨a ^ n, n, rfl⟩) = f z
  have h : f a * 1 = 1 := by rw [mul_one, ha]
  simpa only [one_pow, mul_one] using Localization.awayLift_mk f a z 1 h n

/-- The actual `S≠0` chart ratio `T/S` evaluates to the original expansion coordinate. -/
theorem leftIncidenceProjChart_ratio : leftIncidenceProjChartEvaluation u v
    (Away.mk (gradedIncidenceGrading u v) (gradedIncidence_variable_degreeOne u v 0) 1
      (variableClass u v 1) (by simpa only [one_smul] using gradedIncidence_variable_degreeOne u v 1)) =
    branchCoordinate v false :=
  (leftChartEvaluation_mk u v 1 _ _).trans (leftEvaluation_t u v)

/-- The actual `T≠0` chart ratio `S/T` evaluates to the original expansion coordinate. -/
theorem rightIncidenceProjChart_ratio : rightIncidenceProjChartEvaluation u v
    (Away.mk (gradedIncidenceGrading u v) (gradedIncidence_variable_degreeOne u v 1) 1
      (variableClass u v 0) (by simpa only [one_smul] using gradedIncidence_variable_degreeOne u v 0)) =
    branchCoordinate u true :=
  (rightChartEvaluation_mk u v 1 _ _).trans (rightEvaluation_s u v)

/-- The original coefficients in the `S≠0` chart restrict by the actual left contraction. -/
theorem leftIncidenceProjChart_coefficients (a : A u v) :
    leftIncidenceProjChartEvaluation u v (incidenceProjChartCoefficients u v 0 a) = contractLeft u v a := by
  change leftIncidenceProjChartEvaluation u v (Away.mk (gradedIncidenceGrading u v)
    (gradedIncidence_variable_degreeOne u v 0) 0 (algebraMap (A u v) (Q u v) a)
      (SetLike.algebraMap_mem_graded (gradedIncidenceGrading u v) a)) = _
  rw [leftChartEvaluation_mk]
  change leftIncidenceMap u v (leftIncidenceDehomogenization u v ((E u v).symm (MvPolynomial.C a))) = _
  rw [show (E u v).symm (MvPolynomial.C a) = Polynomial.C (Polynomial.C a) from
    Polynomial.Bivariate.equivMvPolynomial_symm_C a]
  change leftIncidenceMap u v (leftIncidenceDehomogenization u v (algebraMap (A u v) (P₂ u v) a)) = _
  rw [AlgHom.commutes, Polynomial.algebraMap_eq, leftIncidenceMap_C]

/-- The original coefficients in the `T≠0` chart restrict by the actual right contraction. -/
theorem rightIncidenceProjChart_coefficients (a : A u v) :
    rightIncidenceProjChartEvaluation u v (incidenceProjChartCoefficients u v 1 a) = contractRight u v a := by
  change rightIncidenceProjChartEvaluation u v (Away.mk (gradedIncidenceGrading u v)
    (gradedIncidence_variable_degreeOne u v 1) 0 (algebraMap (A u v) (Q u v) a)
      (SetLike.algebraMap_mem_graded (gradedIncidenceGrading u v) a)) = _
  rw [rightChartEvaluation_mk]
  change rightIncidenceMap u v (rightIncidenceDehomogenization u v ((E u v).symm (MvPolynomial.C a))) = _
  rw [show (E u v).symm (MvPolynomial.C a) = Polynomial.C (Polynomial.C a) from
    Polynomial.Bivariate.equivMvPolynomial_symm_C a]
  change rightIncidenceMap u v (rightIncidenceDehomogenization u v (algebraMap (A u v) (P₂ u v) a)) = _
  rw [AlgHom.commutes, Polynomial.algebraMap_eq, rightIncidenceMap_C]

/-- Left dehomogenization on the graded quotient restricts coefficients by the original contraction. -/
theorem leftIncidenceProjectiveEvaluation_coefficients (a : A u v) :
    leftIncidenceProjectiveEvaluation u v (algebraMap (A u v) (Q u v) a) = contractLeft u v a := by
  rw [← leftIncidenceProjChart_coefficients]
  change _ = leftIncidenceProjChartEvaluation u v (Away.mk (gradedIncidenceGrading u v)
    (gradedIncidence_variable_degreeOne u v 0) 0 (algebraMap (A u v) (Q u v) a)
      (SetLike.algebraMap_mem_graded (gradedIncidenceGrading u v) a))
  exact (leftChartEvaluation_mk u v 0 _ _).symm

end WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
