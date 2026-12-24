import Papers.WP.Proof.AlgebraicGeometry.ActualAffineStableCechOriginalProjection
import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicGroundProjOverlapRecovery

/-! Recover the original Cartesian curves by composing the actual
affine Proj recovery with the original affine chart projections. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.AffineDescent.AffineCech
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

section AffineCoordinates

variable {S K : Type} [CommRing S] [CommRing K] [Algebra S K]
    [IsLocallyNoetherian (Spec (CommRingCat.of S))] {g n : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of S)) g n)
    (h : actualStableLogarithmicFiniteFrameProj_hasAffinePositiveCover F)

local notation "p" => F.prestable.projection
local notation "scalarMap" => Spec.map (CommRingCat.ofHom (algebraMap S K))

/-- Projection along the given affine coordinates gives the original
total-curve map from the actual affine Proj recovery. -/
theorem actualStableLogarithmicGroundProj_recovery_of_affineCoordinates_hom
    {T : Scheme.{0}} (v : T ⟶ Spec (CommRingCat.of S))
    (c : Spec (CommRingCat.of K) ≅ T) (hc : c.hom ≫ v = scalarMap) :
    (actualStableLogarithmicGroundProj_recovery_of_affineCoordinates F h v c hc).hom =
      (actualStableLogarithmicGroundProj_affineRecovery (K := K) F h).hom ≫
        markedCartesianRestriction p v c.hom scalarMap hc := by
  apply pullback.hom_ext
  · rw [Category.assoc, markedCartesianRestriction_fst,
      actualStableLogarithmicGroundProj_recovery_of_affineCoordinates_toSource,
      actualStableLogarithmicGroundProj_affineRecovery_toSource]
  · have hSnd : markedCartesianRestriction p v c.hom scalarMap hc ≫ pullback.snd p v =
        pullback.snd p scalarMap ≫ c.hom := pullback.lift_snd _ _ _
    rw [Category.assoc, hSnd, ← Category.assoc,
      actualStableLogarithmicGroundProj_affineRecovery_toBase,
      actualStableLogarithmicGroundProj_recovery_of_affineCoordinates_toBase]

end AffineCoordinates

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    [IsLocallyNoetherian (Spec (CommRingCat.of S))] {g n : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of S)) g n)
    (h : actualStableLogarithmicFiniteFrameProj_hasAffinePositiveCover F)

/-- On the actual left affine chart the recovered original curve map is the
affine Proj comparison followed by the first original Cartesian projection. -/
theorem actualStableLogarithmicGroundProj_leftOverlapRecovery_hom :
    (actualStableLogarithmicGroundProj_leftOverlapRecovery (R := R) F h).hom =
      (actualStableLogarithmicGroundProj_affineRecovery (K := S ⊗[R] S) F h).hom ≫
        actualAffineStableCechLeftTotalMap (R := R) F :=
  actualStableLogarithmicGroundProj_recovery_of_affineCoordinates_hom (K := S ⊗[R] S) F h _
    (affineOverlap_isPullback R S).isoPullback (affineOverlap_isPullback R S).isoPullback_hom_fst

/-- On the actual right affine chart the recovered original curve map is the
affine Proj comparison followed by the second original Cartesian projection. -/
theorem actualStableLogarithmicGroundProj_rightOverlapRecovery_hom :
    (actualStableLogarithmicGroundProj_rightOverlapRecovery (R := R) F h).hom =
      (actualStableLogarithmicGroundProj_affineRecovery (K := RightOverlapScalarRing R S) F h).hom ≫
        actualAffineStableCechRightTotalMap (R := R) F :=
  actualStableLogarithmicGroundProj_recovery_of_affineCoordinates_hom
    (K := RightOverlapScalarRing R S) F h _
    (affineOverlap_isPullback R S).isoPullback
    ((affineOverlap_isPullback R S).isoPullback_hom_snd.trans (affineOverlapRight_eq_scalarMap R S))

end WP.AlgebraicGeometry.MarkedCurves
