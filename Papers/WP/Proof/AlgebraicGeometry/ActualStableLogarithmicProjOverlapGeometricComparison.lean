import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicGroundProjFlatNaturality
import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicGroundProjMarkedIso
import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicGroundProjOverlapProjection

/-! A comparison of the actual logarithmic section algebras induces the
given original marked transition on the recovered Proj overlap. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.AffineDescent.AffineCech
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]
    [IsLocallyNoetherian (Spec (CommRingCat.of S))]
    [IsLocallyNoetherian (Spec (CommRingCat.of (S ⊗[R] S)))] {g n : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of S)) g n)

local notation "Pair" => S ⊗[R] S
local notation "Pair₂" => RightOverlapScalarRing R S
local notation "A" => actualStableLogarithmicFiniteFrameSectionAlgebra F
local notation "G" => actualStableLogarithmicFiniteFrameSectionAlgebra_grade F
local notation "leftGrade" => (fun d => Submodule.baseChange Pair (G d))
local notation "rightGrade" => (fun d => Submodule.baseChange Pair₂ (G d))
local notation "u" => Spec.map (CommRingCat.ofHom (algebraMap R S))
local notation "leftLeg" => pullback.fst u u
local notation "rightLeg" => pullback.snd u u
local notation "affineLeftFamily" => cartesianStableFamily F (affineOverlapLeft R S)
local notation "affineRightFamily" => cartesianStableFamily F (affineOverlapRight R S)

local instance : IsLocallyNoetherian (Spec (CommRingCat.of Pair₂)) :=
  inferInstanceAs (IsLocallyNoetherian (Spec (CommRingCat.of Pair)))

private theorem composeOverlapSquare {P Q X₀ X₁ Y₀ Y₁ Z₀ Z₁ : Scheme}
    (l : P ⟶ X₀) (r : Q ⟶ X₁) (a : X₀ ⟶ X₁) (c : P ⟶ Q)
    (f : X₀ ⟶ Y₀) (g : X₁ ⟶ Y₁) (t : Y₀ ⟶ Y₁)
    (h₁ : l ≫ a = c ≫ r) (h₂ : a ≫ g = f ≫ t)
    (L : Y₀ ⟶ Z₀) (R : Y₁ ⟶ Z₁) (a' : Z₀ ⟶ Z₁)
    (h₃ : t ≫ R = L ≫ a') : ((l ≫ f) ≫ L) ≫ a' = c ≫ (r ≫ g) ≫ R := by
  calc
    _ = l ≫ f ≫ L ≫ a' := by simp only [Category.assoc]
    _ = l ≫ f ≫ t ≫ R := by rw [h₃]
    _ = l ≫ (f ≫ t) ≫ R := by simp only [Category.assoc]
    _ = l ≫ (a ≫ g) ≫ R := by rw [h₂]
    _ = (l ≫ a) ≫ g ≫ R := by simp only [Category.assoc]
    _ = c ≫ (r ≫ g) ≫ R := by rw [h₁]; simp only [Category.assoc]

set_option maxRecDepth 7000 in
set_option maxHeartbeats 2000000 in
-- Projective composition is checked through the four original graded ring equivalences.
/-- The coefficient comparison induced by the original affine marked
transition induces precisely the given original transition on the recovered curves. -/
theorem actualStableLogarithmicGroundProj_overlapCompatibility_of_flatFrameSquare
    (h : actualStableLogarithmicFiniteFrameProj_hasAffinePositiveCover F)
    (a : cartesianStableFamily F leftLeg ≅ cartesianStableFamily F rightLeg)
    (comparison : (Pair ⊗[S] A) ≃+* (Pair₂ ⊗[S] A))
    (hGrade : ∀ d x, comparison x ∈ rightGrade d ↔ x ∈ leftGrade d)
    (hFrame : (actualStableLogarithmicGroundProj_flatFrameIso (K := Pair) F).hom ≫
        (actualStableLogarithmicGroundProj_markedIso
          (actualAffineStableCechTransition F a).hom.symm).hom =
      (projectiveIsoOfDegreeAgreement comparison hGrade).hom ≫
        (actualStableLogarithmicGroundProj_flatFrameIso (K := Pair₂) F).hom) :
    (actualStableLogarithmicGroundProj_leftOverlapRecovery (R := R) F h).hom ≫
        a.hom.iso.hom = (projectiveIsoOfDegreeAgreement comparison hGrade).hom ≫
          (actualStableLogarithmicGroundProj_rightOverlapRecovery (R := R) F h).hom := by
  let a₀ := actualAffineStableCechTransition F a
  let left := actualStableLogarithmicGroundProj_flatFrameIso (K := Pair) F
  let right := actualStableLogarithmicGroundProj_flatFrameIso (K := Pair₂) F
  let middle := actualStableLogarithmicGroundProj_markedIso a₀.hom.symm
  let Q := projectiveIsoOfDegreeAgreement comparison hGrade
  have hIsoHom : left.hom ≫ middle.hom = Q.hom ≫ right.hom := hFrame
  let hL := actualStableLogarithmicFiniteFrameProj_affinePositiveCover_pullback
    F (affineOverlapLeft R S) h
  let hR := actualStableLogarithmicFiniteFrameProj_affinePositiveCover_pullback
    F (affineOverlapRight R S) h
  let rL := actualStableLogarithmicGroundProj_reconstruction affineLeftFamily hL
  let rR := actualStableLogarithmicGroundProj_reconstruction affineRightFamily hR
  let jL := actualAffineStableCechLeftTotalMap (R := R) F
  let jR := actualAffineStableCechRightTotalMap (R := R) F
  have hm : middle.hom ≫ rR.hom = rL.hom ≫ a₀.hom.iso.hom :=
    actualStableLogarithmicGroundProj_markedIso_naturality a₀.hom.symm hL hR
  have hLeft : left.hom ≫ rL.hom =
      (actualStableLogarithmicGroundProj_affineRecovery (K := Pair) F h).hom :=
    actualStableLogarithmicGroundProj_flatFrameIso_reconstruction (K := Pair) F h hL
  have hRight : right.hom ≫ rR.hom =
      (actualStableLogarithmicGroundProj_affineRecovery (K := Pair₂) F h).hom :=
    actualStableLogarithmicGroundProj_flatFrameIso_reconstruction (K := Pair₂) F h hR
  have hOriginal : a₀.hom.iso.hom ≫ jR = jL ≫ a.hom.iso.hom :=
    actualAffineStableCechTransition_originalTotal F a
  rw [actualStableLogarithmicGroundProj_leftOverlapRecovery_hom,
    actualStableLogarithmicGroundProj_rightOverlapRecovery_hom, ← hLeft, ← hRight]
  change ((left.hom ≫ rL.hom) ≫ jL) ≫ a.hom.iso.hom =
    Q.hom ≫ (right.hom ≫ rR.hom) ≫ jR
  exact composeOverlapSquare left.hom right.hom middle.hom Q.hom rL.hom rR.hom
    a₀.hom.iso.hom hIsoHom hm jL jR a.hom.iso.hom hOriginal

end WP.AlgebraicGeometry.MarkedCurves
