import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeCoordinateSwap
import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeLeftIncidenceKernel

/-! The exact affine kernel on the `T=1` chart, using the original node's coordinate exchange. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Polynomial WP.Geometry.NodeAlgebra
open scoped Polynomial.Bivariate

namespace WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

open NodeTensor

variable {B : Type*} [CommRing B] (u v : B)

local instance rightAffineOriginalRingCommRing : CommRing (OriginalRing u v) :=
  inferInstanceAs (CommRing (CoordinateRing B (u * v)))

private abbrev A := OriginalRing u v
private abbrev P := Polynomial (A u v)
private abbrev x (a : B) : CoordinateRing B a := Ideal.Quotient.mk (equationIdeal B a) (innerX B)
private abbrev y (a : B) : CoordinateRing B a := Ideal.Quotient.mk (equationIdeal B a) (outerY B)
private abbrev U : A u v := coefficientHom (u * v) u
private abbrev V : A u v := coefficientHom (u * v) v

private def originalSwap : A u v ≃ₐ[B] A v u :=
  (coordinateRingSwap (u * v)).trans (Ideal.quotientEquivAlgOfEq B (congrArg (equationIdeal B) (mul_comm u v)))

private theorem originalSwap_x : originalSwap u v (x (u * v)) = y (v * u) := by
  rw [originalSwap, AlgEquiv.trans_apply, coordinateRingSwap_x, Ideal.quotientEquivAlgOfEq_mk]

private theorem originalSwap_y : originalSwap u v (y (u * v)) = x (v * u) := by
  rw [originalSwap, AlgEquiv.trans_apply, coordinateRingSwap_y, Ideal.quotientEquivAlgOfEq_mk]

private theorem originalSwap_coeff (c : B) :
    originalSwap u v (coefficientHom (u * v) c) = coefficientHom (v * u) c := (originalSwap u v).commutes c

private abbrev polynomialSwap : P u v ≃ₐ[B] P v u := Polynomial.mapAlgEquiv (originalSwap u v)

private theorem polynomialSwap_C (p : A u v) : polynomialSwap u v (C p) = C (originalSwap u v p) := by
  rw [polynomialSwap, Polynomial.coe_mapAlgEquiv, Polynomial.map_C]
  rfl

private theorem polynomialSwap_X : polynomialSwap u v Polynomial.X = Polynomial.X := by
  rw [polynomialSwap, Polynomial.coe_mapAlgEquiv, Polynomial.map_X]

private theorem polynomialSwap_symm_C (p : A v u) :
    (polynomialSwap u v).symm (C p) = C ((originalSwap u v).symm p) := by
  apply (polynomialSwap u v).injective
  rw [AlgEquiv.apply_symm_apply, polynomialSwap_C, AlgEquiv.apply_symm_apply]

private theorem polynomialSwap_symm_X : (polynomialSwap u v).symm Polynomial.X = Polynomial.X :=
  (polynomialSwap u v).symm_apply_eq.mpr (polynomialSwap_X u v).symm

private theorem rightIncidence_comparison :
    (rightIncidenceMap u v).toRingHom = (coordinateRingSwap u).toRingHom.comp
      ((leftIncidenceMap v u).toRingHom.comp (polynomialSwap u v).toRingHom) := by
  apply Polynomial.ringHom_ext'
  · apply coordinateRingHom_ext (D := CoordinateRing B u) (u * v)
    · intro b
      change rightIncidenceMap u v (C (coefficientHom (u * v) b)) =
        coordinateRingSwap u (leftIncidenceMap v u (polynomialSwap u v (C (coefficientHom (u * v) b))))
      rw [polynomialSwap_C, originalSwap_coeff, rightIncidenceMap_C, leftIncidenceMap_C]
      rw [coefficientHom_eq_algebraMap, coefficientHom_eq_algebraMap, AlgHom.commutes, AlgHom.commutes]
      exact ((coordinateRingSwap u).commutes b).symm
    · change rightIncidenceMap u v (C (x (u * v))) =
        coordinateRingSwap u (leftIncidenceMap v u (polynomialSwap u v (C (x (u * v)))))
      rw [polynomialSwap_C, originalSwap_x, rightIncidenceMap_C, leftIncidenceMap_C]
      have h₁ : contractRight u v (x (u * v)) = x u := Polynomial.aevalAeval_X _ _
      have h₂ : contractLeft v u (y (v * u)) = y u := Polynomial.aevalAeval_Y _ _
      rw [h₁, h₂, coordinateRingSwap_y]
    · change rightIncidenceMap u v (C (y (u * v))) =
        coordinateRingSwap u (leftIncidenceMap v u (polynomialSwap u v (C (y (u * v)))))
      rw [polynomialSwap_C, originalSwap_y, rightIncidenceMap_C, leftIncidenceMap_C]
      have h₁ : contractRight u v (y (u * v)) = coefficientHom u v * y u := Polynomial.aevalAeval_Y _ _
      have h₂ : contractLeft v u (x (v * u)) = coefficientHom u v * x u := Polynomial.aevalAeval_X _ _
      rw [h₁, h₂, map_mul, coordinateRingSwap_coeff, coordinateRingSwap_x]
  · change rightIncidenceMap u v Polynomial.X =
      coordinateRingSwap u (leftIncidenceMap v u (polynomialSwap u v Polynomial.X))
    rw [polynomialSwap_X, leftIncidenceMap_X, rightIncidenceMap_X]
    exact (coordinateRingSwap_x u).symm

/-- The `T=1` incidence map on the actual two-variable coordinate ring. -/
def rightIncidenceDehomogenization : (A u v)[X][Y] →ₐ[A u v] P u v :=
  Polynomial.aevalAeval Polynomial.X 1

/-- The dehomogenized ideal of the right affine chart of the actual dual. -/
def rightIncidenceAffineIdeal : Ideal (P u v) :=
  (incidenceIdeal u v).map (rightIncidenceDehomogenization u v).toRingHom

/-- The two equations on the original `T=1` affine chart. -/
theorem rightIncidenceAffineIdeal_eq_span :
    rightIncidenceAffineIdeal u v = Ideal.span {
      C (U u v) - C (x (u * v)) * Polynomial.X, C (y (u * v)) - C (V u v) * Polynomial.X} := by
  change Ideal.map (rightIncidenceDehomogenization u v).toRingHom
    (Ideal.span {
      innerX (A u v) * C (C (x (u * v))) - outerY (A u v) * C (C (U u v)),
      innerX (A u v) * C (C (V u v)) - outerY (A u v) * C (C (y (u * v)))}) = _
  rw [Ideal.map_span, Set.image_pair]
  change Ideal.span {
    rightIncidenceDehomogenization u v
      (innerX (A u v) * C (C (x (u * v))) - outerY (A u v) * C (C (U u v))),
    rightIncidenceDehomogenization u v
      (innerX (A u v) * C (C (V u v)) - outerY (A u v) * C (C (y (u * v))))} = _
  simp only [rightIncidenceDehomogenization, map_sub, map_mul, innerX, outerY,
    Polynomial.aevalAeval_Y, Polynomial.aevalAeval_C, Polynomial.aeval_X, Polynomial.aeval_C,
    Polynomial.algebraMap_eq, one_mul]
  rw [mul_comm Polynomial.X (C (x (u * v))), mul_comm Polynomial.X (C (V u v)),
    ← neg_sub (C (U u v)) (C (x (u * v)) * Polynomial.X),
    ← neg_sub (C (y (u * v))) (C (V u v) * Polynomial.X), Ideal.span_insert_neg, Ideal.span_pair_neg]

/-- The original right affine incidence map has exactly the dehomogenized incidence kernel. -/
theorem rightIncidenceMap_ker :
    RingHom.ker (rightIncidenceMap u v).toRingHom = rightIncidenceAffineIdeal u v := by
  let e : CoordinateRing B u ≃+* CoordinateRing B u := (coordinateRingSwap u).toRingEquiv
  let m : P u v →+* CoordinateRing B u :=
    (leftIncidenceMap v u).toRingHom.comp (polynomialSwap u v).toRingHom
  have he : RingHom.ker (e.toRingHom.comp m) = RingHom.ker m :=
    RingHom.ker_comp_of_injective (f := e.toRingHom) m e.injective
  rw [rightIncidence_comparison]
  change RingHom.ker (e.toRingHom.comp m) = _
  rw [he]
  dsimp only [m]
  rw [← RingHom.comap_ker, leftIncidenceMap_ker, rightIncidenceAffineIdeal_eq_span]
  let E : P v u ≃+* P u v := (polynomialSwap u v).toRingEquiv.symm
  have hE : (leftIncidenceAffineIdeal v u).comap (polynomialSwap u v).toRingHom =
      (leftIncidenceAffineIdeal v u).map E.toRingHom := Ideal.comap_symm E
  rw [hE, leftIncidenceAffineIdeal_eq_span, Ideal.map_span, Set.image_pair]
  change Ideal.span {
    (polynomialSwap u v).symm (C (x (v * u)) - C (coefficientHom (v * u) v) * Polynomial.X),
    (polynomialSwap u v).symm (C (coefficientHom (v * u) u) - C (y (v * u)) * Polynomial.X)} = _
  have hx : (originalSwap u v).symm (x (v * u)) = y (u * v) :=
    (originalSwap u v).symm_apply_eq.mpr (originalSwap_y u v).symm
  have hy : (originalSwap u v).symm (y (v * u)) = x (u * v) :=
    (originalSwap u v).symm_apply_eq.mpr (originalSwap_x u v).symm
  have hc (b : B) : (originalSwap u v).symm (coefficientHom (v * u) b) = coefficientHom (u * v) b :=
    (originalSwap u v).symm_apply_eq.mpr (originalSwap_coeff u v b).symm
  simp only [map_sub, map_mul, polynomialSwap_symm_C, polynomialSwap_symm_X, hx, hy, hc]
  exact Ideal.span_pair_comm

end WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
