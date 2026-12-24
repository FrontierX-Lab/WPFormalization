import Papers.WP.Proof.AlgebraicGeometry.ActualClutchLoopSections
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalImageEpi

/-! The branch equalizer induces the genuine map of presheafed spaces. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop

variable {K : Type} [Field K] {X Y Z : Scheme.{0}} {g n : ℕ}
local notation "k" => Spec (CommRingCat.of K)
local notation "o" => IsLocalRing.closedPoint K
variable {B : Type} [CommRing B] [Algebra K B]
local notation:max "pt " A:max => Spec (CommRingCat.of A)
namespace Pinch

variable {q : X ⟶ pt K} {a b : pt K ⟶ X} (P : Pinch q a b)
open Opposite AlgebraicGeometry.PresheafedSpace

variable [IsReduced P.Y] (f : X ⟶ Z) (hf : a ≫ f = b ≫ f)
  (d : P.Y.carrier ⟶ Z.carrier) (hd : P.m.base ≫ d = f.base)

theorem injective (U : P.Y.Opens) : Function.Injective (P.m.app U) := by
  let _ := P.onto
  let _ := P.finite
  let _ : IsSchemeTheoreticallyDominant P.m := .of_isDominant P.m
  exact P.m.app_injective _

theorem epi : Epi P.m := by
  let _ := P.onto
  exact actualScheme_epi_of_surjective_of_app_injective P.m P.m.surjective P.injective

def before (U : Z.Opens) : Γ(Z,U) ⟶ Γ(X,P.m ⁻¹ᵁ (Opens.map d).obj U) :=
  f.appLE U _ (by
    change (Opens.map (P.m.base ≫ d)).obj U ≤ (Opens.map f.base).obj U
    rw [hd])

include hf in
theorem desc_ex (U : Z.Opens) :
    ∃ r : Γ(Z,U) ⟶ Γ(P.Y,(Opens.map d).obj U),
      r ≫ P.m.app _ = P.before f d hd U := by
  let V := (Opens.map d).obj U
  let i := P.m.app V
  let m := P.before f d hd U
  have h (x : Γ(Z,U)) : ∃ y, i y = m x :=
    P.image V _ (agree_pull f hf _ x)
  choose t ht using h
  have hi : Function.Injective i := P.injective V
  let r : Γ(Z,U) →+* Γ(P.Y,V) := {
    toFun := t
    map_zero' := hi (by rw [ht,map_zero,map_zero])
    map_one' := hi (by rw [ht,map_one,map_one])
    map_add' := fun x y => hi (by rw [ht,map_add,map_add,ht,ht])
    map_mul' := fun x y => hi (by rw [ht,map_mul,map_mul,ht,ht]) }
  exact ⟨CommRingCat.ofHom r,CommRingCat.hom_ext (RingHom.ext ht)⟩

def desc (U : Z.Opens) := (P.desc_ex f hf d hd U).choose

@[reassoc]
theorem desc_comp (U : Z.Opens) :
    P.desc f hf d hd U ≫ P.m.app _ = P.before f d hd U :=
  (P.desc_ex f hf d hd U).choose_spec

def descended :
    Z.presheaf ⟶ (TopCat.Presheaf.pushforward CommRingCat d).obj P.Y.presheaf where
  app U := P.desc f hf d hd U.unop
  naturality U V t := by
    let i := P.m.app ((Opens.map d).obj V.unop)
    let _ : Mono i := ConcreteCategory.mono_of_injective i (P.injective _)
    change Z.presheaf.map t ≫ P.desc f hf d hd V.unop =
      P.desc f hf d hd U.unop ≫ P.Y.presheaf.map ((Opens.map d).op.map t)
    apply (cancel_mono i).mp
    unfold i
    rw [Category.assoc,desc_comp,Category.assoc,P.m.naturality,desc_comp_assoc]
    unfold before
    rw [Scheme.Hom.map_appLE,Scheme.Hom.appLE_map]

include hf hd in
theorem desc_psh :
    ∃ u : P.Y.toPresheafedSpace ⟶ Z.toPresheafedSpace,
      P.m.toPshHom ≫ u = f.toPshHom := by
  let u : P.Y.toPresheafedSpace ⟶ Z.toPresheafedSpace := ⟨d,P.descended f hf d hd⟩
  refine ⟨u,?_⟩
  apply PresheafedSpace.ext _ _ hd
  apply NatTrans.ext
  funext U
  change (P.desc f hf d hd U.unop ≫ P.m.app _) ≫ _ = f.app U.unop
  rw [desc_comp]
  unfold before
  simp only [Functor.whiskerRight_app,eqToHom_app]
  rw [Scheme.Hom.appLE_map]
  exact f.appLE_eq_app

end Pinch

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop
