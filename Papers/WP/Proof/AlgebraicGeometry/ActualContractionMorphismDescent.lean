import Papers.WP.Proof.AlgebraicGeometry.ActualContractionStructureSheafDescent

/-! Descent of actual scheme morphisms constant on the contraction fibres. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Topology
open AlgebraicGeometry.PresheafedSpace

namespace WP.AlgebraicGeometry.MarkedCurves

private abbrev baseSpace (X : Scheme.{0}) := (X.toLocallyRingedSpace.toPresheafedSpace : TopCat)
private abbrev psh {X Y : Scheme.{0}} (f : X ⟶ Y) := f.toLRSHom.toHom

private theorem pushforwardEq_hom_whisker {X Y : TopCat.{0}} {a b : X ⟶ Y} (h : a = b)
    (F : TopCat.Presheaf CommRingCat X) :
    (TopCat.Presheaf.pushforwardEq h F).hom =
      Functor.whiskerRight (eqToHom (by rw [h] : (Opens.map a).op = (Opens.map b).op)) F := by
  subst b
  ext U
  simp

private theorem pushforwardEq_hom_symm_comp {X Y : TopCat.{0}} {a b : X ⟶ Y} (h : a = b)
    (F : TopCat.Presheaf CommRingCat X) :
    (TopCat.Presheaf.pushforwardEq h.symm F).hom ≫
      (TopCat.Presheaf.pushforwardEq h F).hom = 𝟙 _ := by
  subst b
  ext U : 1
  simp
  rfl

private theorem local_of_presheafedSpace_factorization {E X Z : Scheme.{0}}
    (c : E ⟶ X) (u : E ⟶ Z)
    (v : X.toLocallyRingedSpace.toPresheafedSpace ⟶ Z.toLocallyRingedSpace.toPresheafedSpace)
    (hv : psh c ≫ v = psh u) (hSurj : Function.Surjective c) (y : X) :
    IsLocalHom (v.stalkMap y).hom := by
  obtain ⟨x, rfl⟩ := hSurj y
  have hLocal : IsLocalHom (((psh c ≫ v).stalkMap x).hom) := by
    let e := eqToHom (show Z.presheaf.stalk ((psh c ≫ v).base x) = Z.presheaf.stalk ((psh u).base x) by rw [hv])
    let : IsLocalHom e.hom := isLocalHom_of_isIso e
    have hw : (psh c ≫ v).stalkMap x = e ≫ (psh u).stalkMap x :=
      PresheafedSpace.stalkMap.congr_hom _ _ hv x
    exact (congrArg (fun w => IsLocalHom w.hom) hw).mpr (by rw [CommRingCat.hom_comp]; infer_instance)
  have hcomp : IsLocalHom (((psh c).stalkMap x).hom.comp (v.stalkMap (c x)).hom) := by
    rw [← CommRingCat.hom_comp, ← PresheafedSpace.stalkMap.comp]
    exact hLocal
  exact isLocalHom_of_comp _ ((psh c).stalkMap x).hom

/-- A scheme morphism constant on all point fibres of the actual contraction
descends if the contraction is a topological quotient and induces the original
structure sheaf. Both inputs hold for the actual proper acyclic contraction. -/
theorem actualContraction_exists_morphism_desc
    {E X Z : Scheme.{0}} (c : E ⟶ X) (hQuot : IsQuotientMap c)
    (hApp : ∀ U : X.Opens, IsIso (c.app U)) (u : E ⟶ Z)
    (hFibre : ∀ a b : E, c a = c b → u a = u b) :
    ∃ v : X ⟶ Z, c ≫ v = u := by
  let s := Function.surjInv hQuot.surjective
  have hs : Function.RightInverse s c := Function.rightInverse_surjInv hQuot.surjective
  let v₀ : X → Z := fun x => u (s x)
  have h₀ (x : E) : v₀ (c x) = u x := hFibre _ _ (hs (c x))
  have hCont : Continuous v₀ := hQuot.continuous_iff.mpr (by
    have e : v₀ ∘ c = u := funext h₀
    rw [e]
    exact u.continuous)
  let vBase : baseSpace X ⟶ baseSpace Z := TopCat.ofHom ⟨v₀, hCont⟩
  have hBase : c.base ≫ vBase = u.base := by
    ext x
    exact h₀ x
  let : IsIso c.c := (NatTrans.isIso_iff_isIso_app c.c).mpr fun a => hApp a.unop
  let vc : Z.presheaf ⟶ vBase _* X.presheaf :=
    u.c ≫ (TopCat.Presheaf.pushforwardEq hBase.symm E.presheaf).hom ≫
      (TopCat.Presheaf.pushforward CommRingCat vBase).map (inv c.c)
  let v : X.toLocallyRingedSpace.toPresheafedSpace ⟶ Z.toLocallyRingedSpace.toPresheafedSpace :=
    ⟨vBase, vc⟩
  have hv : psh c ≫ v = psh u := by
    apply PresheafedSpace.ext _ _ hBase
    rw [← pushforwardEq_hom_whisker hBase]
    change (vc ≫ (TopCat.Presheaf.pushforward CommRingCat vBase).map c.c) ≫
      (TopCat.Presheaf.pushforwardEq hBase E.presheaf).hom = u.c
    let P := TopCat.Presheaf.pushforward CommRingCat vBase
    let e := TopCat.Presheaf.pushforwardEq hBase E.presheaf
    let e' := TopCat.Presheaf.pushforwardEq hBase.symm E.presheaf
    have hMap : P.map (inv c.c) ≫ P.map c.c = 𝟙 _ := by
      rw [← P.map_comp, IsIso.inv_hom_id, P.map_id]
    have hE : e'.hom ≫ e.hom = 𝟙 _ := pushforwardEq_hom_symm_comp hBase E.presheaf
    change (u.c ≫ e'.hom ≫ P.map (inv c.c)) ≫ P.map c.c ≫ e.hom = u.c
    calc
      _ = u.c ≫ e'.hom ≫ (P.map (inv c.c) ≫ P.map c.c) ≫ e.hom := by simp only [Category.assoc]
      _ = u.c := by
        change P.map (inv c.c) ≫ P.map c.c = 𝟙 ((c.base ≫ vBase) _* E.presheaf) at hMap
        rw [hMap, Category.id_comp]
        simpa only [Category.assoc, Category.comp_id] using congrArg (u.c ≫ ·) hE
  have hLocal := local_of_presheafedSpace_factorization c u v hv hQuot.surjective
  refine ⟨⟨⟨v, hLocal⟩⟩, ?_⟩
  exact Scheme.Hom.ext' (LocallyRingedSpace.Hom.ext' hv)

end WP.AlgebraicGeometry.MarkedCurves
