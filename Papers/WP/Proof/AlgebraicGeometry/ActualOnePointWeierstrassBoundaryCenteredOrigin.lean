import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassBoundaryCommonCenteredChart
import Papers.WP.Proof.Geometry.GeometricNodalCurveFamilies

/-! A point of the original common node chart exists over every characteristic-zero field. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Polynomial
open WP.Geometry.NodeAlgebra WP.Geometry.Prestable
open WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

namespace WP.AlgebraicGeometry.MarkedCurves

variable (K : Type) [Field K] [CharZero K] (d : K)

private abbrev N := CoordinateRing K
private abbrev F := boundaryCenteredAlgebra d
private abbrev T := actualBoundaryCommonNodeRing K d
private abbrev n := algebraMap (N K) (T K d)
private abbrev v := (actualBoundaryCommonNodePair K d).X
private abbrev delta : N K := (yClass K - xClass K) * algebraMap K (N K) ((2 : K)⁻¹)

/-- Evaluation at the actual origin of the centered affine cubic. -/
def actualBoundaryCenteredOriginEvaluation : F K d →+* K :=
  AdjoinRoot.lift (evalRingHom 0) 0 (by
    simp [boundaryCenteredPolynomial, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C])

omit [CharZero K] in
theorem actualBoundaryCenteredOriginEvaluation_u :
    actualBoundaryCenteredOriginEvaluation K d (boundaryCenteredU d) = 0 := by
  rw [actualBoundaryCenteredOriginEvaluation, AdjoinRoot.lift_of, coe_evalRingHom, eval_X]

omit [CharZero K] in
theorem actualBoundaryCenteredOriginEvaluation_y :
    actualBoundaryCenteredOriginEvaluation K d (boundaryCenteredY d) = 0 := by
  rw [actualBoundaryCenteredOriginEvaluation, AdjoinRoot.lift_root]

omit [CharZero K] in
theorem actualBoundaryCenteredOriginEvaluation_ground (a : K) :
    actualBoundaryCenteredOriginEvaluation K d (algebraMap K (F K d) a) = a := by
  change actualBoundaryCenteredOriginEvaluation K d
    (AdjoinRoot.of (boundaryCenteredPolynomial d) (C a)) = a
  rw [actualBoundaryCenteredOriginEvaluation, AdjoinRoot.lift_of, coe_evalRingHom, eval_C]

private def commonOriginEvaluation {L : Type} [CommRing L] [Algebra K L] (hd : d ≠ 0)
    (w : L) (hw : w ^ 2 = algebraMap K L d) : T K d →+* L := by
  letI : Algebra (N K) L := ((algebraMap K L).comp (nodeResidue K).toRingHom).toAlgebra
  have hX : algebraMap (N K) L (xClass K) = 0 := by
    change algebraMap K L (nodeResidue K (xClass K)) = 0
    rw [nodeResidue_xClass, map_zero]
  have hY : algebraMap (N K) L (yClass K) = 0 := by
    change algebraMap K L (nodeResidue K (yClass K)) = 0
    rw [nodeResidue_yClass, map_zero]
  have hD : algebraMap (N K) L (algebraMap K (N K) d) = algebraMap K L d :=
    congrArg (algebraMap K L) ((nodeResidue K).commutes d)
  have hUnitD : IsUnit (algebraMap K L d) := (isUnit_iff_ne_zero.mpr hd).map (algebraMap K L)
  have hUnitW : IsUnit w := (isUnit_pow_iff (show (2 : ℕ) ≠ 0 by decide)).mp (hw.symm ▸ hUnitD)
  have hUnitTwo : IsUnit (2 : L) := by
    have h : IsUnit (2 : K) := isUnit_iff_ne_zero.mpr (by norm_num)
    simpa only [map_ofNat] using h.map (algebraMap K L)
  have hF : aeval w (actualBoundaryCommonNodePair K d).f = 0 := by
    change aeval w (X ^ 3 - C (algebraMap K (N K) d) * X - C (delta K)) = 0
    simp only [map_sub, map_mul, map_pow, aeval_X, aeval_C]
    simp only [hD, hX, hY, sub_self, zero_mul, sub_zero]
    rw [show w ^ 3 = w ^ 2 * w by ring, hw, sub_self]
  have hG : aeval w (actualBoundaryCommonNodePair K d).g = w * (2 * algebraMap K L d) := by
    change aeval w
      (X * derivative (actualBoundaryNodeRootPolynomial (algebraMap K (N K) d) (delta K))) = _
    rw [actualBoundaryNodeRootPolynomial_derivative]
    simp only [map_sub, map_mul, map_pow, aeval_X, aeval_C, map_ofNat, hw, hD]
    ring
  exact ((actualBoundaryCommonNodePair K d).lift w
    ⟨hF, hG.symm ▸ hUnitW.mul (hUnitTwo.mul hUnitD)⟩).toRingHom

private theorem commonOriginEvaluation_base {L : Type} [CommRing L] [Algebra K L] (hd : d ≠ 0)
    (w : L) (hw : w ^ 2 = algebraMap K L d) (a : N K) :
    commonOriginEvaluation K d hd w hw (n K d a) = algebraMap K L (nodeResidue K a) := by
  let : Algebra (N K) L := ((algebraMap K L).comp (nodeResidue K).toRingHom).toAlgebra
  unfold commonOriginEvaluation
  exact AlgHom.commutes _ a

private theorem commonOriginEvaluation_root {L : Type} [CommRing L] [Algebra K L] (hd : d ≠ 0)
    (w : L) (hw : w ^ 2 = algebraMap K L d) : commonOriginEvaluation K d hd w hw (v K d) = w := by
  let : Algebra (N K) L := ((algebraMap K L).comp (nodeResidue K).toRingHom).toAlgebra
  unfold commonOriginEvaluation
  exact (actualBoundaryCommonNodePair K d).lift_X _ _

private theorem commonOriginEvaluation_curve {L : Type} [CommRing L] [Algebra K L] (hd : d ≠ 0)
    (w : L) (hw : w ^ 2 = algebraMap K L d) :
    (commonOriginEvaluation K d hd w hw).comp (actualBoundaryCenteredToCommon K d) =
      (algebraMap K L).comp (actualBoundaryCenteredOriginEvaluation K d) := by
  let e := commonOriginEvaluation K d hd w hw
  apply AdjoinRoot.ringHom_ext
  · apply Polynomial.ringHom_ext
    · intro a
      change e (actualBoundaryCenteredToCommon K d (algebraMap K (F K d) a)) =
        algebraMap K L (actualBoundaryCenteredOriginEvaluation K d (algebraMap K (F K d) a))
      rw [actualBoundaryCenteredToCommon_ground, actualBoundaryCenteredOriginEvaluation_ground]
      change e (n K d (algebraMap K (N K) a)) = _
      rw [commonOriginEvaluation_base, AlgHom.commutes, Algebra.algebraMap_self_apply]
    · change e (actualBoundaryCenteredToCommon K d (boundaryCenteredU d)) =
        algebraMap K L (actualBoundaryCenteredOriginEvaluation K d (boundaryCenteredU d))
      rw [actualBoundaryCenteredToCommon_u, actualBoundaryCenteredOriginEvaluation_u, map_zero]
      change e (v K d ^ 2 - n K d (algebraMap K (N K) d)) = 0
      rw [map_sub, map_pow, commonOriginEvaluation_root, commonOriginEvaluation_base,
        AlgHom.commutes, Algebra.algebraMap_self_apply, hw, sub_self]
  · change e (actualBoundaryCenteredToCommon K d (boundaryCenteredY d)) =
        algebraMap K L (actualBoundaryCenteredOriginEvaluation K d (boundaryCenteredY d))
    rw [actualBoundaryCenteredToCommon_y, actualBoundaryCenteredOriginEvaluation_y, map_zero]
    change e ((n K d (xClass K) + n K d (yClass K)) *
      n K d (algebraMap K (N K) ((2 : K)⁻¹))) = 0
    simp [e, commonOriginEvaluation_base, nodeResidue_xClass, nodeResidue_yClass]

set_option maxHeartbeats 1150000 in
-- Only a prime of the square-root algebra is used to select the chart point.
/-- The origin of the original centered affine curve has the actual common étale node
chart over its own characteristic-zero field, without a rational splitting assumption. -/
theorem actualBoundaryCenteredNode_neighbourhood (hd : d ≠ 0) :
    Nonempty (NodeNeighbourhood (Spec.map (CommRingCat.ofHom (algebraMap K (F K d))))
      (Spec.map (CommRingCat.ofHom (actualBoundaryCenteredOriginEvaluation K d))
        (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum K))) := by
  let P : Polynomial K := X ^ 2 - C d
  let L := AdjoinRoot P
  have hDegree : P.degree = 2 := degree_X_pow_sub_C (by decide : 0 < (2 : ℕ)) d
  let : Nontrivial L := AdjoinRoot.nontrivial P (by rw [hDegree]; decide)
  let w := AdjoinRoot.root P
  have hw : w ^ 2 = algebraMap K L d := by
    apply sub_eq_zero.mp
    simpa only [P, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, ← AdjoinRoot.algebraMap_eq]
      using AdjoinRoot.eval₂_root P
  let z : Spec (CommRingCat.of L) := Classical.choice inferInstance
  let e := Spec.map (CommRingCat.ofHom (commonOriginEvaluation K d hd w hw))
  let ground := Spec.map (CommRingCat.ofHom (algebraMap K L))
  let f := Spec.map (CommRingCat.ofHom (actualBoundaryCenteredToCommon K d))
  let t := Spec.map (CommRingCat.ofHom (n K d))
  have hz : ground z = (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum K) := Subsingleton.elim _ _
  have hf : e ≫ f =
      ground ≫ Spec.map (CommRingCat.ofHom (actualBoundaryCenteredOriginEvaluation K d)) := by
    change Spec.map (CommRingCat.ofHom (commonOriginEvaluation K d hd w hw)) ≫
      Spec.map (CommRingCat.ofHom (actualBoundaryCenteredToCommon K d)) =
      Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫
        Spec.map (CommRingCat.ofHom (actualBoundaryCenteredOriginEvaluation K d))
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (commonOriginEvaluation_curve K d hd w hw))
  have ht : e ≫ t = ground ≫ Spec.map (CommRingCat.ofHom (nodeResidue K).toRingHom) := by
    change Spec.map (CommRingCat.ofHom (commonOriginEvaluation K d hd w hw)) ≫
      Spec.map (CommRingCat.ofHom (n K d)) =
      Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫
        Spec.map (CommRingCat.ofHom (nodeResidue K).toRingHom)
    rw [← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    exact RingHom.ext (commonOriginEvaluation_base K d hd w hw)
  refine ⟨{
    U := Spec (CommRingCat.of (T K d))
    toCurve := f
    toNode := t
    curveEtale := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
      (actualBoundaryCenteredToCommon_etale K d)
    nodeEtale := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
      (RingHom.etale_algebraMap.mpr inferInstance)
    point := e z
    curve_point := ?_
    origin_point := ?_
    ground_square := ?_ }⟩
  · rw [← Scheme.Hom.comp_apply, hf, Scheme.Hom.comp_apply, hz]
  · rw [← Scheme.Hom.comp_apply, ht, Scheme.Hom.comp_apply, hz, Spec.map_apply]
    exact PrimeSpectrum.ext (RingHom.ker_eq_comap_bot _).symm
  · change Spec.map (CommRingCat.ofHom (actualBoundaryCenteredToCommon K d)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K (F K d))) =
      Spec.map (CommRingCat.ofHom (n K d)) ≫ nodeGround K
    rw [nodeGround, ← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    exact RingHom.ext (actualBoundaryCenteredToCommon_ground K d)

end WP.AlgebraicGeometry.MarkedCurves
