import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicFramedPair

/-! Read the original pair map on fixed coefficient rings, before importing the full
arbitrary-base section transport. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.AffineDescent.AffineCech
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

private theorem conjugatedRingHom_eq {X Y U V : Type}
    [CommRing X] [CommRing Y] [CommRing U] [CommRing V]
    (l : X ≃+* U) (r : Y ≃+* V) (m m' : U →+* V) (f : X →+* Y)
    (hm : m = m') (hp : ∀ x, m' (l x) = r (f x)) :
    r.symm.toRingHom.comp (m.comp l.toRingHom) = f := by
  subst m'
  apply RingHom.ext
  intro x
  change r.symm (m (l x)) = f x
  rw [hp x, RingEquiv.symm_apply_apply]

private theorem originalInverse {B : Scheme.{0}} {g n : ℕ}
    {F H : StableMarkedCurveFamily B g n} (e : F ≅ H) :
    MarkedFamilyIso.symm (Iso.hom e) = Iso.inv e := by
  have h : e.hom ≫ (show H ⟶ F from MarkedFamilyIso.symm (Iso.hom e)) = 𝟙 F :=
    MarkedFamilyIso.ext_iso (Iso.ext e.hom.iso.hom_inv_id)
  exact (cancel_epi e.hom).mp (h.trans e.hom_inv_id.symm)

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S] {g n : ℕ}
  (F : StableMarkedCurveFamily (Spec (CommRingCat.of S)) g n)

local notation "Pair" => S ⊗[R] S
local notation "Pair₂" => RightOverlapScalarRing R S
local notation "F₁" => cartesianStableFamily F (affineOverlapLeft R S)
local notation "F₂" => cartesianStableFamily F (affineOverlapRight R S)
local notation "coeff" => actualStableLogarithmicSectionAlgebra_arbitraryBase

variable (A : ActualStableLogarithmicFiniteFramesArbitraryBase F)
    (a : cartesianStableFamily F (pullback.fst (Spec.algebraMap R S) (Spec.algebraMap R S)) ≅
      cartesianStableFamily F (pullback.snd (Spec.algebraMap R S) (Spec.algebraMap R S)))

local instance : Algebra R (coeff F A) :=
  ((algebraMap S (coeff F A)).comp (algebraMap R S)).toAlgebra
local instance : IsScalarTower R S (coeff F A) := IsScalarTower.of_algebraMap_eq fun _ => rfl

local notation "e" => actualAffineStableCechTransition F a

set_option maxRecDepth 7000 in
set_option maxHeartbeats 1800000 in
-- Keep the actual frame systems fixed before converting the marked inverse on one input.
/-- The original transition of the two marked families in fixed frames is the conjugate
of the action of their inverse arrow on their genuine section rings. -/
theorem actualStableLogarithmicFramedPair_inverseAction
    (B : ActualStableLogarithmicFiniteFramesArbitraryBase F₁)
    (C : ActualStableLogarithmicFiniteFramesArbitraryBase F₂) :
    let l := actualStableLogarithmicFlatSections (K := Pair) F A B
    let r := actualStableLogarithmicFlatSections (K := Pair₂) F A C
    let m := actualStableLogarithmicSectionAlgebra_familyIso_arbitraryBase
      (F := F₁) (H := F₂) (Iso.inv e) B C
    let p := actualStableLogarithmicFramedPair F A a B C
    r.toRingEquiv.symm.toRingHom.comp (m.toRingEquiv.toRingHom.comp l.toRingEquiv.toRingHom) =
      p.map.toRingEquiv.toRingHom := by
  let l := actualStableLogarithmicFlatSections (K := Pair) F A B
  let r := actualStableLogarithmicFlatSections (K := Pair₂) F A C
  let p := actualStableLogarithmicFramedPair F A a B C
  let read (b : F₂ ⟶ F₁) : coeff F₁ B →+* coeff F₂ C :=
    (actualStableLogarithmicSectionAlgebra_familyIso_arbitraryBase
      (F := F₁) (H := F₂) b B C).toRingEquiv.toRingHom
  have hm : read (Iso.inv e) = read (MarkedFamilyIso.symm (Iso.hom e)) :=
    congrArg read (originalInverse e).symm
  exact conjugatedRingHom_eq l.toRingEquiv r.toRingEquiv (read (Iso.inv e))
    (read (MarkedFamilyIso.symm (Iso.hom e))) p.map.toRingEquiv.toRingHom hm p.square

end WP.AlgebraicGeometry.MarkedCurves

end
