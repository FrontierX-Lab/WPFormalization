import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeIncidenceProjEvaluation
import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeIncidenceProjRelations

/-! Both standard opens of the genuine projective incidence scheme are the actual expansion charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory HomogeneousLocalization Polynomial
open scoped WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

private theorem ringHom_bijective_of_comp {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    (a : R →+* S) (b : S →+* T) (c : R →+* T) (w : b.comp a = c)
    (ha : Function.Surjective a) (hc : Function.Surjective c) (h : RingHom.ker c ≤ RingHom.ker a) :
    Function.Bijective b := by
  constructor
  · intro x y hxy
    obtain ⟨p, rfl⟩ := ha x
    obtain ⟨q, rfl⟩ := ha y
    have hw (z : R) : b (a z) = c z := RingHom.congr_fun w z
    have hc' : c p = c q := (hw p).symm.trans (hxy.trans (hw q))
    have hp : p - q ∈ RingHom.ker c := by
      change c (p - q) = 0
      rw [map_sub, hc', sub_self]
    have hq : a (p - q) = 0 := RingHom.mem_ker.mp (h hp)
    simpa only [map_sub, sub_eq_zero] using hq
  · intro t
    obtain ⟨p, hp⟩ := hc t
    exact ⟨a p, (RingHom.congr_fun w p).trans hp⟩

variable {B : Type*} [CommRing B] (u v : B)

local instance affineChartsOriginalRingCommRing : CommRing (OriginalRing u v) :=
  inferInstanceAs (CommRing (NodeTensor.CoordinateRing B (u * v)))

private abbrev A := OriginalRing u v

local instance affineChartsOneVariableCommRing : CommRing (Polynomial (A u v)) := Polynomial.commRing
local instance affineChartsNodeCommRing (a : B) : CommRing (NodeTensor.CoordinateRing B a) :=
  Ideal.Quotient.commRing (NodeTensor.equationIdeal B a)

private theorem leftChartEvaluation_polynomial :
    (leftIncidenceProjChartEvaluation u v).comp (polynomialToIncidenceProjChart u v 0) =
      (leftIncidenceMap u v).toRingHom := by
  apply Polynomial.ringHom_ext
  · intro a
    rw [RingHom.comp_apply, polynomialToIncidenceProjChart, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    change leftIncidenceProjChartEvaluation u v (incidenceProjChartCoefficients u v 0 a) =
      leftIncidenceMap u v (Polynomial.C a)
    rw [leftIncidenceProjChart_coefficients, leftIncidenceMap_C]
  · rw [RingHom.comp_apply, polynomialToIncidenceProjChart, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    change leftIncidenceProjChartEvaluation u v (incidenceProjChartRatio u v 0 1) = leftIncidenceMap u v Polynomial.X
    rw [leftIncidenceMap_X]
    exact leftIncidenceProjChart_ratio u v

private theorem rightChartEvaluation_polynomial :
    (rightIncidenceProjChartEvaluation u v).comp (polynomialToIncidenceProjChart u v 1) =
      (rightIncidenceMap u v).toRingHom := by
  apply Polynomial.ringHom_ext
  · intro a
    rw [RingHom.comp_apply, polynomialToIncidenceProjChart, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    change rightIncidenceProjChartEvaluation u v (incidenceProjChartCoefficients u v 1 a) =
      rightIncidenceMap u v (Polynomial.C a)
    rw [rightIncidenceProjChart_coefficients, rightIncidenceMap_C]
  · rw [RingHom.comp_apply, polynomialToIncidenceProjChart, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    change rightIncidenceProjChartEvaluation u v (incidenceProjChartRatio u v 1 0) = rightIncidenceMap u v Polynomial.X
    rw [rightIncidenceMap_X]
    exact rightIncidenceProjChart_ratio u v

/-- The `S≠0` homogeneous degree-zero localization is the actual left affine expansion ring. -/
def leftIncidenceProjChartEquiv : IncidenceProjChartRing u v 0 ≃+* NodeTensor.CoordinateRing B v :=
  RingEquiv.ofBijective (leftIncidenceProjChartEvaluation u v)
    (ringHom_bijective_of_comp _ _ _ (leftChartEvaluation_polynomial u v)
      (polynomialToIncidenceProjChart_surjective u v 0) (leftIncidenceMap_surjective u v)
      (leftIncidenceProjChart_kernel_le u v))

/-- The `T≠0` homogeneous degree-zero localization is the actual right affine expansion ring. -/
def rightIncidenceProjChartEquiv : IncidenceProjChartRing u v 1 ≃+* NodeTensor.CoordinateRing B u :=
  RingEquiv.ofBijective (rightIncidenceProjChartEvaluation u v)
    (ringHom_bijective_of_comp _ _ _ (rightChartEvaluation_polynomial u v)
      (polynomialToIncidenceProjChart_surjective u v 1) (rightIncidenceMap_surjective u v)
      (rightIncidenceProjChart_kernel_le u v))

/-- The `S≠0` open of the actual incidence Proj is the original left affine expansion scheme. -/
def leftIncidenceProjChartIso :
    (markedNodeIncidenceProj_open u v 0).toScheme ≅ Spec (CommRingCat.of (NodeTensor.CoordinateRing B v)) :=
  Proj.basicOpenIsoSpec (gradedIncidenceGrading u v) _ (gradedIncidence_variable_degreeOne u v 0) Nat.zero_lt_one ≪≫
    Scheme.Spec.mapIso (leftIncidenceProjChartEquiv u v).symm.toCommRingCatIso.op

/-- The `T≠0` open of the actual incidence Proj is the original right affine expansion scheme. -/
def rightIncidenceProjChartIso :
    (markedNodeIncidenceProj_open u v 1).toScheme ≅ Spec (CommRingCat.of (NodeTensor.CoordinateRing B u)) :=
  Proj.basicOpenIsoSpec (gradedIncidenceGrading u v) _ (gradedIncidence_variable_degreeOne u v 1) Nat.zero_lt_one ≪≫
    Scheme.Spec.mapIso (rightIncidenceProjChartEquiv u v).symm.toCommRingCatIso.op

end WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
