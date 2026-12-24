import Papers.WP.Proof.AlgebraicGeometry.ActualClutchLoopPresheaf

/-! Pinching is the actual coequalizer of the two marked sections in schemes. -/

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
open _root_.Topology

theorem fibre_relation (f : X ⟶ Z) (hf : a ≫ f = b ≫ f) (x y : X)
    (h : P.m x = P.m y) : f x = f y := by
  have ha : f (a o) = f (b o) := congrArg (fun u : pt K ⟶ Z => u o) hf
  by_cases hx : P.m x = P.origin
  · have hy : P.m y = P.origin := h.symm.trans hx
    rcases (P.point_fibre _).mp hx with rfl|rfl <;>
      rcases (P.point_fibre _).mp hy with rfl|rfl
    · rfl
    · exact ha
    · exact ha.symm
    rfl
  have hu (t : X) (ht : P.m t ≠ P.origin) : t ∈ P.V := by
    rw [← P.local_preimage]
    exact (P.mem_off _).mpr ht
  exact congrArg f (P.off_injective (hu x hx) (hu y (h ▸ hx)) h)

theorem quotient : IsQuotientMap P.m := by
  let _ := P.finite
  let _ := P.onto
  exact P.m.isClosedMap.isQuotientMap P.m.continuous P.m.surjective

theorem desc_base (f : X ⟶ Z) (hf : a ≫ f = b ≫ f) :
    ∃ d : P.Y.carrier ⟶ Z.carrier, P.m.base ≫ d = f.base := by
  let s := Function.surjInv P.quotient.surjective
  let v := fun y => f (s y)
  have he (x : X) : v (P.m x) = f x :=
    P.fibre_relation f hf _ _ (Function.rightInverse_surjInv P.quotient.surjective _)
  have hc : Continuous v := P.quotient.continuous_iff.mpr
    ((show v ∘ P.m = f from funext he).symm ▸ f.continuous)
  exact ⟨TopCat.ofHom ⟨v,hc⟩,ConcreteCategory.hom_ext _ _ he⟩

private theorem localStalk_of_surjectiveProjection {A B T : Scheme.{0}}
    (f : A ⟶ B) (p : A ⟶ T)
    (u : B.toPresheafedSpace ⟶ T.toPresheafedSpace) (hu : f.toPshHom ≫ u = p.toPshHom)
    (x : A) : IsLocalHom (u.stalkMap (f x)).hom := by
  let e : T.presheaf.stalk (u.base (f x)) ⟶ T.presheaf.stalk (p x) :=
    eqToHom (congrArg (fun v : A.toPresheafedSpace ⟶ T.toPresheafedSpace ↦
      T.presheaf.stalk (v.base x)) hu)
  have he : u.stalkMap (f x) ≫ f.stalkMap x = e ≫ p.stalkMap x :=
    (PresheafedSpace.stalkMap.comp f.toPshHom u x).symm.trans
      (PresheafedSpace.stalkMap.congr_hom _ _ hu x)
  have h : IsLocalHom ((u.stalkMap (f x) ≫ f.stalkMap x).hom) := by
    rw [he]
    let _ : IsIso e := inferInstanceAs (IsIso (eqToHom _))
    let _ : IsLocalHom e.hom := isLocalHom_of_isIso e
    change IsLocalHom ((p.stalkMap x).hom.comp e.hom)
    exact RingHom.isLocalHom_comp _ _
  exact isLocalHom_of_comp (u.stalkMap (f x)).hom (f.stalkMap x).hom

theorem existsUnique_desc [IsReduced P.Y] (f : X ⟶ Z) (hf : a ≫ f = b ≫ f) :
    ∃! v : P.Y ⟶ Z, P.m ≫ v = f := by
  let _ := P.epi
  obtain ⟨d,hd⟩ := P.desc_base f hf
  obtain ⟨u,hu⟩ := P.desc_psh f hf d hd
  have hl (y : P.Y) : IsLocalHom (u.stalkMap y).hom := by
    obtain ⟨x,rfl⟩ := P.quotient.surjective y
    exact localStalk_of_surjectiveProjection _ _ u hu x
  let v : P.Y ⟶ Z := ⟨⟨u,hl⟩⟩
  have hv : P.m ≫ v = f := Scheme.Hom.ext' (LocallyRingedSpace.Hom.ext' hu)
  exact ⟨v,hv,fun w hw => (cancel_epi P.m).mp (hw.trans hv.symm)⟩

end Pinch

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop
