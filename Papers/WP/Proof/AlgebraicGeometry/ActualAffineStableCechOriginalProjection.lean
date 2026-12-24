import Papers.WP.Proof.AlgebraicGeometry.ActualAffineStableCechTransition
import Papers.WP.Proof.AlgebraicGeometry.StableMarkedPseudofunctorDescentProjections

/-! The affine chart of the original marked overlap recovers the
given transition on both projections of the literal Cartesian curves. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.AffineDescent.AffineCech
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] {g n : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of S)) g n)

local notation "u" => Spec.map (CommRingCat.ofHom (algebraMap R S))
local notation "leftLeg" => pullback.fst u u
local notation "rightLeg" => pullback.snd u u
local notation "affineLeftLeg" => affineOverlapLeft R S
local notation "affineRightLeg" => affineOverlapRight R S
local notation "p" => F.prestable.projection

private abbrev coordinates := (affineOverlap_isPullback R S).isoPullback

/-- The first affine Cartesian total scheme maps to the first original
Cartesian total scheme along the actual affine overlap coordinates. -/
abbrev actualAffineStableCechLeftTotalMap :=
  markedCartesianRestriction p leftLeg (coordinates (R := R) (S := S)).hom affineLeftLeg
    (affineOverlap_isPullback R S).isoPullback_hom_fst

/-- The second affine Cartesian total scheme maps to the second original
Cartesian total scheme along the same actual affine coordinates. -/
abbrev actualAffineStableCechRightTotalMap :=
  markedCartesianRestriction p rightLeg (coordinates (R := R) (S := S)).hom affineRightLeg
    (affineOverlap_isPullback R S).isoPullback_hom_snd

set_option maxRecDepth 7000 in
set_option maxHeartbeats 750000 in
-- The two projections of the original right Cartesian scheme detect the transition.
/-- The affine marked comparison induces the given original marked
comparison on the actual original Cartesian total schemes. -/
theorem actualAffineStableCechTransition_originalTotal
    (a : cartesianStableFamily F leftLeg ≅ cartesianStableFamily F rightLeg) :
    (actualAffineStableCechTransition F a).hom.iso.hom ≫
        actualAffineStableCechRightTotalMap (R := R) F =
      actualAffineStableCechLeftTotalMap (R := R) F ≫ a.hom.iso.hom := by
  let f := (actualAffineStableCechTransition F a).hom.iso.hom
  let c := (coordinates (R := R) (S := S)).hom
  let l := actualAffineStableCechLeftTotalMap (R := R) F
  let r := actualAffineStableCechRightTotalMap (R := R) F
  let x := pullback.fst p affineLeftLeg
  let w := pullback.snd p affineLeftLeg
  have hx : x ≫ p = w ≫ affineLeftLeg := pullback.condition
  have hl : pullback.lift x w hx = 𝟙 (pullback p affineLeftLeg) := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.id_comp]
    · rw [pullback.lift_snd, Category.id_comp]
  have ht := actualAffineStableCechTransition_total F a w x hx
  dsimp only at ht
  rw [hl, Category.id_comp] at ht
  have hFirst : f ≫ pullback.fst p affineRightLeg = l ≫ a.hom.iso.hom ≫ pullback.fst p rightLeg :=
    ht
  have hSecond : f ≫ pullback.snd p affineRightLeg = pullback.snd p affineLeftLeg :=
    (actualAffineStableCechTransition F a).hom.hom_over
  have hOver : a.hom.iso.hom ≫ pullback.snd p rightLeg = pullback.snd p leftLeg := a.hom.hom_over
  change f ≫ r = l ≫ a.hom.iso.hom
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, show r ≫ pullback.fst p rightLeg =
      pullback.fst p affineRightLeg from markedCartesianRestriction_fst _ _ _ _ _, hFirst]
  · have hr : r ≫ pullback.snd p rightLeg = pullback.snd p affineRightLeg ≫ c :=
      pullback.lift_snd _ _ _
    have hl' : l ≫ pullback.snd p leftLeg = pullback.snd p affineLeftLeg ≫ c :=
      pullback.lift_snd _ _ _
    rw [Category.assoc, hr, ← Category.assoc f, hSecond, Category.assoc l, hOver, hl']

end WP.AlgebraicGeometry.MarkedCurves
