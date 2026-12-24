import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassBoundaryCenteredAffine
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassBoundaryCoordinatePairs
import Papers.WP.Proof.Geometry.Node.NodeCoordinateEquivalence
import Mathlib.RingTheory.RingHom.Etale

/-! A common étale chart over the original centered cubic and the original split node. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Polynomial
open WP.Geometry.NodeAlgebra
open WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

namespace WP.AlgebraicGeometry.MarkedCurves

private theorem standardEtaleRingHom_ext {R S : Type*} [CommRing R] [CommRing S]
    (P : StandardEtalePair R) (f g : P.Ring →+* S)
    (hBase : f.comp (algebraMap R P.Ring) = g.comp (algebraMap R P.Ring))
    (hRoot : f P.X = g P.X) : f = g := by
  let : Algebra R S := (f.comp (algebraMap R P.Ring)).toAlgebra
  let F : P.Ring →ₐ[R] S := ⟨f, fun _ => rfl⟩
  let G : P.Ring →ₐ[R] S := ⟨g, fun r => (RingHom.congr_fun hBase r).symm⟩
  exact congrArg AlgHom.toRingHom (P.hom_ext (show F P.X = G P.X from hRoot))

variable (K : Type) [Field K] [CharZero K] (d : K)

private abbrev N := CoordinateRing K
private abbrev F := boundaryCenteredAlgebra d
private abbrev halfC := algebraMap K (F K d) ((2 : K)⁻¹)
private abbrev delta : N K := (yClass K - xClass K) * algebraMap K (N K) ((2 : K)⁻¹)

/-- The original split-node presentation of the common chart. -/
abbrev actualBoundaryCommonNodePair := actualBoundarySplitNodePair (algebraMap K (N K) d) (delta K)

abbrev actualBoundaryCommonNodeRing := (actualBoundaryCommonNodePair K d).Ring

private abbrev T := actualBoundaryCommonNodeRing K d
private abbrev n := algebraMap (N K) (T K d)
private abbrev ν := (n K d).comp (algebraMap K (N K))
private abbrev a := n K d (xClass K)
private abbrev b := n K d (yClass K)
private abbrev v := (actualBoundaryCommonNodePair K d).X
private abbrev D := ν K d d
private abbrev u := v K d ^ 2 - D K d
private abbrev y := (a K d + b K d) * ν K d ((2 : K)⁻¹)

private theorem commonCoordinates :
    v K d ^ 2 = u K d + D K d ∧ y K d ^ 2 = u K d ^ 2 * (u K d + D K d) ∧
      y K d - u K d * v K d = a K d ∧ y K d + u K d * v K d = b K d := by
  have hHalf : 2 * ν K d ((2 : K)⁻¹) = 1 := by
    rw [show (2 : T K d) = ν K d 2 from (map_ofNat (ν K d) 2).symm, ← map_mul]
    simp
  have hNode : a K d * b K d = 0 := by
    change n K d (xClass K) * n K d (yClass K) = 0
    rw [← map_mul, xClass_mul_yClass, map_zero]
  have hRoot : v K d ^ 3 - D K d * v K d = (b K d - a K d) * ν K d ((2 : K)⁻¹) := by
    have h := actualBoundarySplitNodePair_X_relation (algebraMap K (N K) d) (delta K)
    simpa only [delta, map_mul, map_sub, RingHom.comp_apply] using h
  exact actualBoundaryNode_inverseCoordinates (D K d) (a K d) (b K d) (v K d)
    (ν K d ((2 : K)⁻¹)) hHalf hNode hRoot

/-- The original centered cube maps to the literal common affine ring. -/
def actualBoundaryCenteredToCommon : F K d →+* T K d :=
  let q := eval₂RingHom (ν K d) (u K d)
  AdjoinRoot.lift q (y K d) (by
    have hX : q X = u K d := eval₂_X _ _
    have hC : q (C d) = D K d := eval₂_C _ _
    rw [boundaryCenteredPolynomial, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C,
      map_mul, map_pow, map_add, hX, hC]
    exact sub_eq_zero.mpr (commonCoordinates K d).2.1)

theorem actualBoundaryCenteredToCommon_u :
    actualBoundaryCenteredToCommon K d (boundaryCenteredU d) = u K d := by
  rw [actualBoundaryCenteredToCommon, AdjoinRoot.lift_of]
  exact eval₂_X _ _

theorem actualBoundaryCenteredToCommon_y :
    actualBoundaryCenteredToCommon K d (boundaryCenteredY d) = y K d := by
  rw [actualBoundaryCenteredToCommon, AdjoinRoot.lift_root]

theorem actualBoundaryCenteredToCommon_ground (t : K) :
    actualBoundaryCenteredToCommon K d (algebraMap K (F K d) t) = ν K d t := by
  change actualBoundaryCenteredToCommon K d (AdjoinRoot.of (boundaryCenteredPolynomial d) (C t)) = _
  rw [actualBoundaryCenteredToCommon, AdjoinRoot.lift_of]
  exact eval₂_C _ _

private theorem hHalf : 2 * halfC K d = 1 := by
  rw [show (2 : F K d) = algebraMap K (F K d) 2 from (map_ofNat _ 2).symm, ← map_mul]
  simp

private abbrev curvePair := actualBoundaryCurveNodePair (algebraMap K (F K d) d)
  (boundaryCenteredU d) (halfC K d) (hHalf K d)
private abbrev F' := (curvePair K d).Ring
private abbrev c := algebraMap (F K d) (F' K d)
private abbrev γ := (c K d).comp (algebraMap K (F K d))
private abbrev u' := c K d (boundaryCenteredU d)
private abbrev y' := c K d (boundaryCenteredY d)
private abbrev v' := (curvePair K d).X
private abbrev c' := γ K d ((2 : K)⁻¹)
private abbrev a' := y' K d - u' K d * v' K d
private abbrev b' := y' K d + u' K d * v' K d

private theorem curvePair_v_sq : v' K d ^ 2 = u' K d + γ K d d := by
  simpa only [map_add, RingHom.comp_apply] using
    actualBoundaryCurveNodePair_X_relation (algebraMap K (F K d) d)
      (boundaryCenteredU d) (halfC K d) (hHalf K d)

private theorem curvePair_y_sq : y' K d ^ 2 = u' K d ^ 2 * (u' K d + γ K d d) := by
  simpa only [map_pow, map_mul, map_add, RingHom.comp_apply] using
    congrArg (c K d) (boundaryCentered_relation d)

set_option maxHeartbeats 800000 in
-- The standard étale localizations are presented over different affine bases.
private def curvePairToCommon : F' K d →+* T K d := by
  letI : Algebra (F K d) (T K d) := (actualBoundaryCenteredToCommon K d).toAlgebra
  have hv : (curvePair K d).HasMap (v K d) := by
    constructor
    · change aeval (v K d) (X ^ 2 - C (boundaryCenteredU d + algebraMap K (F K d) d)) = 0
      simp only [map_sub, map_add, map_pow, aeval_X, aeval_C]
      change v K d ^ 2 - (actualBoundaryCenteredToCommon K d (boundaryCenteredU d) +
        actualBoundaryCenteredToCommon K d (algebraMap K (F K d) d)) = 0
      rw [actualBoundaryCenteredToCommon_u, actualBoundaryCenteredToCommon_ground,
        (commonCoordinates K d).1, sub_self]
    · have h : IsUnit (aeval (v K d)
        (X * derivative (actualBoundaryNodeRootPolynomial (algebraMap K (N K) d) (delta K)))) :=
        (actualBoundaryCommonNodePair K d).hasMap_X.2
      rw [actualBoundaryNodeRootPolynomial_derivative] at h
      change IsUnit (aeval (v K d) (X * (C 3 * X ^ 2 - C (algebraMap K (F K d) d))))
      simp only [map_mul, map_sub, map_pow, aeval_X, aeval_C, map_ofNat] at h ⊢
      change IsUnit (v K d * (3 * v K d ^ 2 -
        actualBoundaryCenteredToCommon K d (algebraMap K (F K d) d)))
      rw [actualBoundaryCenteredToCommon_ground]
      exact h
  exact ((curvePair K d).lift (v K d) hv).toRingHom

private def splitEvaluation : Polynomial (Polynomial K) →+* F' K d :=
  eval₂RingHom (eval₂RingHom (γ K d) (a' K d)) (b' K d)

private def splitToCurvePair : N K →+* F' K d := by
  have h : nodeIdeal K ≤ RingHom.ker (splitEvaluation K d) := by
    apply Ideal.span_le.mpr
    rw [Set.singleton_subset_iff]
    change splitEvaluation K d (innerX K * outerY K) = 0
    simp only [splitEvaluation, innerX, outerY, map_mul, coe_eval₂RingHom, eval₂_C, eval₂_X]
    exact actualBoundaryNode_branchProduct (γ K d d) (u' K d) (y' K d) (v' K d)
      (curvePair_v_sq K d) (curvePair_y_sq K d)
  exact Ideal.Quotient.lift _ _ (fun _ ha => h ha)

private theorem splitToCurvePair_x : splitToCurvePair K d (xClass K) = a' K d := by
  change splitEvaluation K d (C X) = a' K d
  simp [splitEvaluation]

private theorem splitToCurvePair_y : splitToCurvePair K d (yClass K) = b' K d := by
  change splitEvaluation K d X = b' K d
  simp [splitEvaluation]

private theorem splitToCurvePair_ground (t : K) :
    splitToCurvePair K d (algebraMap K (N K) t) = γ K d t := by
  change splitEvaluation K d (C (C t)) = γ K d t
  simp [splitEvaluation]

private theorem curvePair_half : 2 * c' K d = 1 := by
  change 2 * (c K d) (halfC K d) = 1
  simpa only [map_mul, map_ofNat, map_one] using congrArg (c K d) (hHalf K d)

set_option maxHeartbeats 800000 in
-- The inverse uses the two original branch coordinates and the same adjoined root.
private def commonToCurvePair : T K d →+* F' K d := by
  letI : Algebra (N K) (F' K d) := (splitToCurvePair K d).toAlgebra
  have hA : algebraMap (N K) (F' K d) (xClass K) = a' K d := splitToCurvePair_x K d
  have hB : algebraMap (N K) (F' K d) (yClass K) = b' K d := splitToCurvePair_y K d
  have hC : algebraMap (N K) (F' K d) (algebraMap K (N K) ((2 : K)⁻¹)) = c' K d :=
    splitToCurvePair_ground K d ((2 : K)⁻¹)
  have hD : algebraMap (N K) (F' K d) (algebraMap K (N K) d) = γ K d d :=
    splitToCurvePair_ground K d d
  have hRoot : v' K d ^ 3 - γ K d d * v' K d = (b' K d - a' K d) * c' K d := by
    calc
      _ = (v' K d ^ 2 - γ K d d) * v' K d := by ring
      _ = u' K d * v' K d := by rw [curvePair_v_sq, add_sub_cancel_right]
      _ = _ := by
        rw [show b' K d - a' K d = (u' K d * v' K d) * 2 by dsimp only [a', b']; ring,
          mul_assoc, curvePair_half, mul_one]
  have hv : (actualBoundaryCommonNodePair K d).HasMap (v' K d) := by
    constructor
    · change aeval (v' K d) (X ^ 3 - C (algebraMap K (N K) d) * X - C (delta K)) = 0
      simp only [map_sub, map_mul, map_pow, aeval_X, aeval_C]
      rw [hD, hA, hB, hC]
      exact sub_eq_zero.mpr hRoot
    · have h : IsUnit (aeval (v' K d)
        (X * (C 3 * X ^ 2 - C (algebraMap K (F K d) d)))) := (curvePair K d).hasMap_X.2
      change IsUnit (aeval (v' K d)
        (X * derivative (actualBoundaryNodeRootPolynomial (algebraMap K (N K) d) (delta K))))
      rw [actualBoundaryNodeRootPolynomial_derivative]
      simp only [map_mul, map_sub, map_pow, aeval_X, aeval_C, map_ofNat] at h ⊢
      change IsUnit (v' K d * (3 * v' K d ^ 2 -
        algebraMap (N K) (F' K d) (algebraMap K (N K) d)))
      rw [hD]
      exact h
  exact ((actualBoundaryCommonNodePair K d).lift (v' K d) hv).toRingHom

private theorem curvePairToCommon_base (t : F K d) :
    curvePairToCommon K d (c K d t) = actualBoundaryCenteredToCommon K d t := by
  let : Algebra (F K d) (T K d) := (actualBoundaryCenteredToCommon K d).toAlgebra
  unfold curvePairToCommon
  exact AlgHom.commutes _ t

private theorem commonToCurvePair_base (t : N K) :
    commonToCurvePair K d (n K d t) = splitToCurvePair K d t := by
  let : Algebra (N K) (F' K d) := (splitToCurvePair K d).toAlgebra
  unfold commonToCurvePair
  exact AlgHom.commutes _ t

private theorem curvePairToCommon_root : curvePairToCommon K d (v' K d) = v K d := by
  let : Algebra (F K d) (T K d) := (actualBoundaryCenteredToCommon K d).toAlgebra
  unfold curvePairToCommon
  exact (curvePair K d).lift_X _ _

private theorem commonToCurvePair_root : commonToCurvePair K d (v K d) = v' K d := by
  let : Algebra (N K) (F' K d) := (splitToCurvePair K d).toAlgebra
  unfold commonToCurvePair
  exact (actualBoundaryCommonNodePair K d).lift_X _ _

set_option maxHeartbeats 900000 in
-- Evaluate the inverse on the two adjoined coordinates and on constants.
private theorem commonToCurvePair_centered :
    (commonToCurvePair K d).comp (actualBoundaryCenteredToCommon K d) = c K d := by
  apply AdjoinRoot.ringHom_ext
  · apply Polynomial.ringHom_ext
    · intro t
      change commonToCurvePair K d (actualBoundaryCenteredToCommon K d (algebraMap K (F K d) t)) =
        γ K d t
      rw [actualBoundaryCenteredToCommon_ground]
      change commonToCurvePair K d (n K d (algebraMap K (N K) t)) = _
      rw [commonToCurvePair_base, splitToCurvePair_ground]
    · change commonToCurvePair K d (actualBoundaryCenteredToCommon K d (boundaryCenteredU d)) =
        u' K d
      rw [actualBoundaryCenteredToCommon_u]
      change commonToCurvePair K d (v K d ^ 2 - n K d (algebraMap K (N K) d)) = _
      rw [map_sub, map_pow, commonToCurvePair_root, commonToCurvePair_base, splitToCurvePair_ground,
        curvePair_v_sq, add_sub_cancel_right]
  · change commonToCurvePair K d (actualBoundaryCenteredToCommon K d (boundaryCenteredY d)) = y' K d
    rw [actualBoundaryCenteredToCommon_y]
    change commonToCurvePair K d ((n K d (xClass K) + n K d (yClass K)) *
      n K d (algebraMap K (N K) ((2 : K)⁻¹))) = _
    rw [map_mul, map_add, commonToCurvePair_base, commonToCurvePair_base, commonToCurvePair_base,
      splitToCurvePair_x, splitToCurvePair_y, splitToCurvePair_ground]
    calc
      _ = y' K d * (2 * c' K d) := by dsimp only [a', b']; ring
      _ = _ := by rw [curvePair_half, mul_one]

set_option maxHeartbeats 900000 in
-- The original node ring has two nested polynomial generators.
private theorem curvePairToCommon_node :
    (curvePairToCommon K d).comp (splitToCurvePair K d) = n K d := by
  apply Ideal.Quotient.ringHom_ext
  apply Polynomial.ringHom_ext
  · let q := Ideal.Quotient.mk (nodeIdeal K)
    let f := (((curvePairToCommon K d).comp (splitToCurvePair K d)).comp q).comp C
    let g := ((n K d).comp q).comp C
    have h : f = g := by
      apply Polynomial.ringHom_ext
      · intro t
        change curvePairToCommon K d (splitToCurvePair K d (algebraMap K (N K) t)) = ν K d t
        rw [splitToCurvePair_ground]
        change curvePairToCommon K d (c K d (algebraMap K (F K d) t)) = _
        rw [curvePairToCommon_base, actualBoundaryCenteredToCommon_ground]
      · change curvePairToCommon K d (splitToCurvePair K d (xClass K)) = a K d
        rw [splitToCurvePair_x]
        simpa only [a', u', y', map_sub, map_mul, curvePairToCommon_base, curvePairToCommon_root,
          actualBoundaryCenteredToCommon_u, actualBoundaryCenteredToCommon_y] using
          (commonCoordinates K d).2.2.1
    intro t
    exact RingHom.congr_fun h t
  · change curvePairToCommon K d (splitToCurvePair K d (yClass K)) = b K d
    rw [splitToCurvePair_y]
    simpa only [b', u', y', map_add, map_mul, curvePairToCommon_base, curvePairToCommon_root,
      actualBoundaryCenteredToCommon_u, actualBoundaryCenteredToCommon_y] using
        (commonCoordinates K d).2.2.2

private theorem curvePairToCommon_left :
    (commonToCurvePair K d).comp (curvePairToCommon K d) = RingHom.id _ := by
  apply standardEtaleRingHom_ext (curvePair K d)
  · apply RingHom.ext
    intro t
    change commonToCurvePair K d (curvePairToCommon K d (c K d t)) = c K d t
    rw [curvePairToCommon_base]
    exact RingHom.congr_fun (commonToCurvePair_centered K d) t
  · change commonToCurvePair K d (curvePairToCommon K d (v' K d)) = v' K d
    rw [curvePairToCommon_root, commonToCurvePair_root]

private theorem curvePairToCommon_right :
    (curvePairToCommon K d).comp (commonToCurvePair K d) = RingHom.id _ := by
  apply standardEtaleRingHom_ext (actualBoundaryCommonNodePair K d)
  · apply RingHom.ext
    intro t
    change curvePairToCommon K d (commonToCurvePair K d (n K d t)) = n K d t
    rw [commonToCurvePair_base]
    exact RingHom.congr_fun (curvePairToCommon_node K d) t
  · change curvePairToCommon K d (commonToCurvePair K d (v K d)) = v K d
    rw [commonToCurvePair_root, curvePairToCommon_root]

/-- The common node morphism to the actual centered curve is étale. -/
theorem actualBoundaryCenteredToCommon_etale : (actualBoundaryCenteredToCommon K d).Etale := by
  have hl : Function.LeftInverse (commonToCurvePair K d) (curvePairToCommon K d) :=
    RingHom.congr_fun (curvePairToCommon_left K d)
  have hr : Function.RightInverse (commonToCurvePair K d) (curvePairToCommon K d) :=
    RingHom.congr_fun (curvePairToCommon_right K d)
  have he : (curvePairToCommon K d).Etale :=
    RingHom.Etale.of_bijective ⟨hl.injective, hr.surjective⟩
  have hc : (c K d).Etale := RingHom.etale_algebraMap.mpr inferInstance
  have h : (curvePairToCommon K d).comp (c K d) = actualBoundaryCenteredToCommon K d :=
    RingHom.ext (curvePairToCommon_base K d)
  rw [← h]
  exact RingHom.Etale.stableUnderComposition _ _ hc he

end WP.AlgebraicGeometry.MarkedCurves
