import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeLaurentCoordinates
import Mathlib.RingTheory.Localization.Away.Basic

/-! The two affine charts of the universal expansion at the diagonal point of a node. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Polynomial WP.Geometry.NodeAlgebra
open scoped Polynomial.Bivariate

namespace WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

variable {B : Type*} [CommRing B]

private abbrev NodeRing (a : B) := NodeTensor.CoordinateRing B a

private def x (a : B) : NodeRing a := Ideal.Quotient.mk (NodeTensor.equationIdeal B a) (innerX B)

private def y (a : B) : NodeRing a := Ideal.Quotient.mk (NodeTensor.equationIdeal B a) (outerY B)

private def coefficient (a c : B) : NodeRing a :=
  (inferInstance : Algebra B (NodeTensor.CoordinateRing B a)).algebraMap.toFun c

private theorem xy (a : B) : x a * y a = coefficient a a :=
  NodeTensor.coordinate_relation B a

private theorem coefficient_mul (a c d : B) :
    coefficient a (c * d) = coefficient a c * coefficient a d :=
  map_mul (algebraMap B (NodeTensor.CoordinateRing B a)) c d

variable {A : Type*} [CommRing A] [Algebra B A]

private def evaluate (a : B) (p q : A) (h : p * q = algebraMap B A a) :
    NodeRing a →ₐ[B] A :=
  Ideal.Quotient.liftₐ (NodeTensor.equationIdeal B a) (Polynomial.aevalAeval p q) (by
    change NodeTensor.equationIdeal B a ≤ RingHom.ker (Polynomial.aevalAeval p q).toRingHom
    rw [NodeTensor.equationIdeal, Ideal.span_le]
    rintro _ ⟨rfl⟩
    change Polynomial.aevalAeval p q (NodeTensor.equation B a) = 0
    rw [NodeTensor.equation, map_sub, map_mul]
    simp [innerX, outerY, h])

@[simp] private theorem evaluate_x (a : B) (p q : A) (h : p * q = algebraMap B A a) :
    evaluate a p q h (x a) = p := Polynomial.aevalAeval_X p q

@[simp] private theorem evaluate_y (a : B) (p q : A) (h : p * q = algebraMap B A a) :
    evaluate a p q h (y a) = q := Polynomial.aevalAeval_Y p q

private theorem coordinate_ext {a : B} {f g : NodeRing a →ₐ[B] A}
    (hx : f (x a) = g (x a)) (hy : f (y a) = g (y a)) : f = g := by
  apply Ideal.Quotient.algHom_ext
  apply (Polynomial.aevalAevalEquiv B A).symm.injective
  exact Prod.ext hx hy

variable (u v : B)

/-- The original node after choosing a point with coordinates `u, v`. -/
abbrev OriginalRing := NodeRing (u * v)

/-- The first expansion chart, with coordinates `t, y` and equation `ty=v`. -/
abbrev LeftChart := NodeRing v

/-- The second expansion chart, with coordinates `x, s` and equation `xs=u`. -/
abbrev RightChart := NodeRing u

/-- The contraction on the first actual affine chart sends `x` to `ut`. -/
def contractLeft : OriginalRing u v →ₐ[B] LeftChart v :=
  evaluate (u * v) (coefficient v u * x v) (y v) (by
    change (coefficient v u * x v) * y v = coefficient v (u * v)
    calc
      (coefficient v u * x v) * y v = coefficient v u * (x v * y v) :=
        mul_assoc (coefficient v u) (x v) (y v)
      _ = coefficient v u * coefficient v v :=
        congrArg (coefficient v u * ·) (xy v)
      _ = coefficient v (u * v) := (coefficient_mul v u v).symm)

/-- The contraction on the second actual affine chart sends `y` to `vs`. -/
def contractRight : OriginalRing u v →ₐ[B] RightChart u :=
  evaluate (u * v) (x u) (coefficient u v * y u) (by
    change x u * (coefficient u v * y u) = coefficient u (u * v)
    calc
      x u * (coefficient u v * y u) = coefficient u v * (x u * y u) :=
        mul_left_comm (x u) (coefficient u v) (y u)
      _ = coefficient u v * coefficient u u :=
        congrArg (coefficient u v * ·) (xy u)
      _ = coefficient u (v * u) := (coefficient_mul u v u).symm
      _ = coefficient u (u * v) := congrArg (coefficient u) (mul_comm v u))

/-- Restriction of the first chart to its Laurent overlap with the second. -/
def leftOverlap : LeftChart v →ₐ[B] LaurentPolynomial B := NodeLaurent.coordinateMap B v false

/-- Restriction of the second chart to the same Laurent overlap, where `s=t⁻¹`. -/
def rightOverlap : RightChart u →ₐ[B] LaurentPolynomial B :=
  evaluate u (LaurentPolynomial.C u * LaurentPolynomial.T 1) (LaurentPolynomial.T (-1))
    (by
      rw [mul_assoc, ← LaurentPolynomial.T_add]
      norm_num)

@[simp] private theorem map_coefficient {a : B} (f : NodeRing a →ₐ[B] A) (c : B) :
    f (coefficient a c) = algebraMap B A c :=
  f.commutes c

/-- The two chart contractions coincide over the common Laurent coordinates. -/
theorem contract_agrees_on_overlap :
    (leftOverlap v).comp (contractLeft u v) = (rightOverlap u).comp (contractRight u v) := by
  apply coordinate_ext
  · simp only [AlgHom.comp_apply, contractLeft, contractRight, evaluate_x,
      map_mul, map_coefficient, rightOverlap]
    rw [show leftOverlap v (x v) = LaurentPolynomial.T 1 by
      simp [leftOverlap, x, NodeLaurent.xValue]]
    rfl
  · simp only [AlgHom.comp_apply, contractLeft, contractRight, evaluate_y,
      map_mul, map_coefficient, rightOverlap]
    rw [show leftOverlap v (y v) = LaurentPolynomial.C v * LaurentPolynomial.T (-1) by
      simp [leftOverlap, y, NodeLaurent.yValue]]
    rfl

/-- The original chosen section of the singular curve. -/
def originalMark : OriginalRing u v →ₐ[B] B := evaluate (u * v) u v (by simp)

/-- The exceptional marked section on the first chart has `t=1`. -/
def leftMark : LeftChart v →ₐ[B] B := evaluate v 1 v (by simp)

/-- The same marked section on the second chart has `s=1`. -/
def rightMark : RightChart u →ₐ[B] B := evaluate u u 1 (by simp)

/-- Contraction carries the first marked chart to the actual original section. -/
theorem leftMark_contract : (leftMark v).comp (contractLeft u v) = originalMark u v := by
  apply coordinate_ext <;> simp [leftMark, contractLeft, originalMark]

/-- Contraction carries the second marked chart to the same original section. -/
theorem rightMark_contract : (rightMark u).comp (contractRight u v) = originalMark u v := by
  apply coordinate_ext <;> simp [rightMark, contractRight, originalMark]

def branchCoordinate (a : B) (right : Bool) : NodeRing a :=
  if right then y a else x a

abbrev BranchLocalization (a : B) (right : Bool) :=
  Localization.Away (branchCoordinate a right)

def overlapMap (a : B) (right : Bool) : NodeRing a →ₐ[B] LaurentPolynomial B :=
  if right then rightOverlap a else leftOverlap a

private theorem overlapMap_x (a : B) (right : Bool) :
    overlapMap a right (x a) =
      if right then LaurentPolynomial.C a * LaurentPolynomial.T 1 else LaurentPolynomial.T 1 := by
  cases right
  · simp [overlapMap, leftOverlap, x, NodeLaurent.xValue]
  · simp [overlapMap, rightOverlap]

private theorem overlapMap_y (a : B) (right : Bool) :
    overlapMap a right (y a) =
      if right then LaurentPolynomial.T (-1) else LaurentPolynomial.C a * LaurentPolynomial.T (-1) := by
  cases right
  · simp [overlapMap, leftOverlap, y, NodeLaurent.yValue]
  · simp [overlapMap, rightOverlap]

private theorem overlapMap_branchCoordinate (a : B) (right : Bool) :
    overlapMap a right (branchCoordinate a right) =
      LaurentPolynomial.T (if right then -1 else 1) := by
  cases right <;> simp [branchCoordinate, overlapMap_x, overlapMap_y]

private theorem overlapMap_branchCoordinate_isUnit (a : B) (right : Bool) :
    IsUnit (overlapMap a right (branchCoordinate a right)) := by
  rw [overlapMap_branchCoordinate]
  exact LaurentPolynomial.isUnit_T _

private def toLaurent (a : B) (right : Bool) : BranchLocalization a right →ₐ[B] LaurentPolynomial B :=
  IsLocalization.Away.liftAlgHom (f := overlapMap a right) (branchCoordinate a right)
    (overlapMap_branchCoordinate_isUnit a right)

private def chartInclusion (a : B) (right : Bool) (z : NodeRing a) : BranchLocalization a right :=
  (inferInstance : Algebra (NodeRing a) (BranchLocalization a right)).algebraMap.toFun z

@[simp] private theorem toLaurent_chartInclusion (a : B) (right : Bool) (z : NodeRing a) :
    toLaurent a right (chartInclusion a right z) = overlapMap a right z :=
  IsLocalization.Away.lift_eq _ (overlapMap_branchCoordinate_isUnit a right) _

private theorem chartInclusion_mul (a : B) (right : Bool) (z w : NodeRing a) :
    chartInclusion a right (z * w) = chartInclusion a right z * chartInclusion a right w :=
  (inferInstance : Algebra (NodeRing a) (BranchLocalization a right)).algebraMap.map_mul' z w

private theorem chartInclusion_coefficient (a c : B) (right : Bool) :
    chartInclusion a right (coefficient a c) = algebraMap B (BranchLocalization a right) c :=
  (IsScalarTower.algebraMap_apply B (NodeRing a) (BranchLocalization a right) c).symm

private def localCoordinateUnit (a : B) (right : Bool) : (BranchLocalization a right)ˣ :=
  (IsLocalization.Away.algebraMap_isUnit (S := BranchLocalization a right)
    (branchCoordinate a right)).unit

private theorem localCoordinateUnit_val (a : B) (right : Bool) :
    (localCoordinateUnit a right : BranchLocalization a right) =
      chartInclusion a right (branchCoordinate a right) :=
  (IsLocalization.Away.algebraMap_isUnit _).unit_spec

private def laurentUnit (a : B) (right : Bool) : (BranchLocalization a right)ˣ :=
  if right then (localCoordinateUnit a right)⁻¹ else localCoordinateUnit a right

private def fromLaurent (a : B) (right : Bool) : LaurentPolynomial B →ₐ[B] BranchLocalization a right where
  __ := LaurentPolynomial.eval₂ (algebraMap B (BranchLocalization a right)) (laurentUnit a right)
  commutes' c := LaurentPolynomial.eval₂_C _ _ c

private theorem fromLaurent_T (a : B) (right : Bool) (n : ℤ) :
    fromLaurent a right (LaurentPolynomial.T n) =
      (↑(laurentUnit a right ^ n) : BranchLocalization a right) :=
  LaurentPolynomial.eval₂_T _ _ n

private theorem fromLaurent_overlapMap (a : B) (right : Bool) :
    (fromLaurent a right).comp (overlapMap a right) =
      IsScalarTower.toAlgHom B (NodeRing a) (BranchLocalization a right) := by
  have hxy : chartInclusion a right (x a) * chartInclusion a right (y a) =
      algebraMap B (BranchLocalization a right) a := by
    rw [← chartInclusion_mul, xy, chartInclusion_coefficient]
  apply coordinate_ext
  · change fromLaurent a right (overlapMap a right (x a)) = chartInclusion a right (x a)
    rw [overlapMap_x]
    cases right
    · simp [fromLaurent_T, laurentUnit, localCoordinateUnit_val, branchCoordinate]
    · simp only [ite_true, map_mul, fromLaurent_T, zpow_one, laurentUnit]
      rw [show fromLaurent a true (LaurentPolynomial.C a) =
        algebraMap B (BranchLocalization a true) a from (fromLaurent a true).commutes a,
        Units.mul_inv_eq_iff_eq_mul, localCoordinateUnit_val]
      exact hxy.symm
  · change fromLaurent a right (overlapMap a right (y a)) = chartInclusion a right (y a)
    rw [overlapMap_y]
    cases right
    · simp only [Bool.false_eq_true, ite_false, map_mul, fromLaurent_T, zpow_neg_one, laurentUnit]
      rw [show fromLaurent a false (LaurentPolynomial.C a) =
        algebraMap B (BranchLocalization a false) a from (fromLaurent a false).commutes a,
        Units.mul_inv_eq_iff_eq_mul, localCoordinateUnit_val]
      exact hxy.symm.trans (mul_comm (chartInclusion a false (x a)) (chartInclusion a false (y a)))
    · simp [fromLaurent_T, laurentUnit, localCoordinateUnit_val, branchCoordinate]

private theorem fromLaurent_toLaurent (a : B) (right : Bool) :
    (fromLaurent a right).comp (toLaurent a right) = AlgHom.id B _ := by
  apply AlgHom.coe_ringHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers (branchCoordinate a right))
  apply RingHom.ext
  intro z
  change fromLaurent a right (toLaurent a right (chartInclusion a right z)) = chartInclusion a right z
  rw [toLaurent_chartInclusion]
  exact AlgHom.congr_fun (fromLaurent_overlapMap a right) z

private theorem toLaurent_fromLaurent (a : B) (right : Bool) :
    (toLaurent a right).comp (fromLaurent a right) = AlgHom.id B _ := by
  apply AlgHom.coe_ringHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : B[X]))
  apply Polynomial.ringHom_ext'
  · apply RingHom.ext
    intro c
    change toLaurent a right (fromLaurent a right (Polynomial.toLaurent (Polynomial.C c))) =
      Polynomial.toLaurent (Polynomial.C c)
    rw [Polynomial.toLaurent_C]
    exact ((toLaurent a right).comp (fromLaurent a right)).commutes c
  · change toLaurent a right (fromLaurent a right (Polynomial.toLaurent Polynomial.X)) =
      Polynomial.toLaurent Polynomial.X
    rw [Polynomial.toLaurent_X, fromLaurent_T, zpow_one]
    cases right
    · simp only [laurentUnit, Bool.false_eq_true, ite_false, localCoordinateUnit_val,
        toLaurent_chartInclusion, overlapMap_branchCoordinate]
    · have h : (Units.map (toLaurent a true).toMonoidHom (localCoordinateUnit a true) :
          LaurentPolynomial B) = LaurentPolynomial.T (-1) := by
        change toLaurent a true (localCoordinateUnit a true) = _
        rw [localCoordinateUnit_val, toLaurent_chartInclusion, overlapMap_branchCoordinate]
        rfl
      simp only [laurentUnit, ite_true]
      change (↑(Units.map (toLaurent a true).toMonoidHom ((localCoordinateUnit a true)⁻¹)) :
        LaurentPolynomial B) = LaurentPolynomial.T 1
      rw [map_inv]
      apply Units.inv_eq_of_mul_eq_one_right
      rw [h, ← LaurentPolynomial.T_add]
      norm_num

/-- The actual Laurent overlap is the first affine chart localized at `t`
and the second affine chart localized at `s`, with reciprocal coordinates. -/
def branchLocalizationIso (a : B) (right : Bool) :
    BranchLocalization a right ≃ₐ[B] LaurentPolynomial B :=
  AlgEquiv.ofAlgHom (toLaurent a right) (fromLaurent a right)
    (toLaurent_fromLaurent a right) (fromLaurent_toLaurent a right)

theorem branchLocalizationIso_toAlgHom_comp (a : B) (right : Bool) :
    (branchLocalizationIso a right).toAlgHom.comp
      (IsScalarTower.toAlgHom B (NodeRing a) (BranchLocalization a right)) = overlapMap a right :=
  AlgHom.ext fun z => toLaurent_chartInclusion a right z

/-- Both chart markings are restrictions of evaluation at one on the genuine Laurent overlap. -/
def laurentMark (B : Type*) [CommRing B] : LaurentPolynomial B →ₐ[B] B where
  __ := LaurentPolynomial.eval₂ (RingHom.id B) 1
  commutes' c := LaurentPolynomial.eval₂_C _ _ c

private theorem laurentMark_left :
    (laurentMark B).comp (leftOverlap v) = leftMark v := by
  apply coordinate_ext
  · simp only [AlgHom.comp_apply, leftMark, evaluate_x]
    rw [show leftOverlap v (x v) = LaurentPolynomial.T 1 from overlapMap_x v false]
    simp [laurentMark]
  · simp only [AlgHom.comp_apply, leftMark, evaluate_y]
    rw [show leftOverlap v (y v) = LaurentPolynomial.C v * LaurentPolynomial.T (-1) from
      overlapMap_y v false]
    simp [laurentMark]

theorem laurentMark_contractLeft :
    ((laurentMark B).comp (leftOverlap v)).comp (contractLeft u v) = originalMark u v := by
  rw [laurentMark_left, leftMark_contract]

end WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
