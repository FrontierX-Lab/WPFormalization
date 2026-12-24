import Papers.WP.Proof.AlgebraicGeometry.ActualAffineCechSchemeOverlap
import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicGroundProjAffineRecovery

/-! The logarithmic Proj recovers each actual Cartesian leg of the
original double base in its original affine tensor coordinates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.AffineDescent.AffineCech
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    [IsLocallyNoetherian (Spec (CommRingCat.of S))] {g n : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of S)) g n)
    (h : actualStableLogarithmicFiniteFrameProj_hasAffinePositiveCover F)

local notation "G" => actualStableLogarithmicFiniteFrameSectionAlgebra_grade F
local notation "Pair" => S ⊗[R] S
local notation "Pair₂" => RightOverlapScalarRing R S
local notation "u" => Spec.map (CommRingCat.ofHom (algebraMap R S))
local notation "leftLeg" => pullback.fst u u
local notation "rightLeg" => pullback.snd u u

private abbrev coordinates := (affineOverlap_isPullback R S).isoPullback

omit [IsLocallyNoetherian (Spec (CommRingCat.of S))] in
private theorem coordinates_right :
    (coordinates (R := R) (S := S)).hom ≫ rightLeg =
      Spec.map (CommRingCat.ofHom (algebraMap S Pair₂)) :=
  (affineOverlap_isPullback R S).isoPullback_hom_snd.trans (affineOverlapRight_eq_scalarMap R S)

/-- The left-leg logarithmic Proj is the actual original Cartesian marked total curve. -/
def actualStableLogarithmicGroundProj_leftOverlapRecovery :
    Proj (fun d => (G d).baseChange Pair) ≅ pullback F.prestable.projection leftLeg :=
  actualStableLogarithmicGroundProj_recovery_of_affineCoordinates (K := Pair) F h leftLeg
    (coordinates (R := R) (S := S)) (affineOverlap_isPullback R S).isoPullback_hom_fst

/-- The right-leg logarithmic Proj is the actual original Cartesian marked total curve. -/
def actualStableLogarithmicGroundProj_rightOverlapRecovery :
    Proj (fun d => (G d).baseChange Pair₂) ≅ pullback F.prestable.projection rightLeg :=
  actualStableLogarithmicGroundProj_recovery_of_affineCoordinates (K := Pair₂) F h rightLeg
    (coordinates (R := R) (S := S)) (coordinates_right (R := R) (S := S))

/-- On the left leg, the first projection agrees with scalar extension
of the actual logarithmic section Proj over the original affine base. -/
theorem actualStableLogarithmicGroundProj_leftOverlapRecovery_toSource :
    (actualStableLogarithmicGroundProj_leftOverlapRecovery (R := R) F h).hom ≫
        pullback.fst F.prestable.projection leftLeg =
      gradedProjScalarChange (S := Pair) G ≫
        (actualStableLogarithmicGroundProj_reconstruction F h).hom :=
  actualStableLogarithmicGroundProj_recovery_of_affineCoordinates_toSource (K := Pair) F h leftLeg
    (coordinates (R := R) (S := S)) (affineOverlap_isPullback R S).isoPullback_hom_fst

/-- On the right leg, the first projection agrees with scalar extension
through the other actual tensor inclusion. -/
theorem actualStableLogarithmicGroundProj_rightOverlapRecovery_toSource :
    (actualStableLogarithmicGroundProj_rightOverlapRecovery (R := R) F h).hom ≫
        pullback.fst F.prestable.projection rightLeg =
      gradedProjScalarChange (S := Pair₂) G ≫
        (actualStableLogarithmicGroundProj_reconstruction F h).hom :=
  actualStableLogarithmicGroundProj_recovery_of_affineCoordinates_toSource (K := Pair₂) F h rightLeg
    (coordinates (R := R) (S := S)) (coordinates_right (R := R) (S := S))

end WP.AlgebraicGeometry.MarkedCurves
