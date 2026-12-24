import Papers.WP.Proof.AlgebraicGeometry.ActualReducedClosedUnionSheaf
import Papers.WP.Proof.AlgebraicGeometry.ActualReducedClosedUnionTopology

/-! The topological and sectionwise pullbacks produce the morphism of
presheafed spaces extending compatible maps on an actual closed union. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Scheme.IdealSheafData TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X Y : Scheme.{0}} (I J : X.IdealSheafData)

private abbrev leftPart := inclusion (le_sup_left : I ≤ I ⊔ J)
private abbrev rightPart := inclusion (le_sup_right : J ≤ I ⊔ J)

private def onSections {A : Scheme.{0}} (i : A ⟶ X) (a : A ⟶ Y)
    (b : X.carrier ⟶ Y.carrier) (h : i.base ≫ b = a.base) (U : Y.Opens) :
    Γ(Y, U) ⟶ Γ(A, i ⁻¹ᵁ (Opens.map b).obj U) :=
  a.appLE U _ (by
    change (Opens.map (i.base ≫ b)).obj U ≤ (Opens.map a.base).obj U
    rw [h])

private theorem sameAppLE {A B : Scheme.{0}} {a b : A ⟶ B} (h : a = b)
    (U : B.Opens) (V : A.Opens) (e : V ≤ a ⁻¹ᵁ U) (e' : V ≤ b ⁻¹ᵁ U) :
    a.appLE U V e = b.appLE U V e' := by
  subst b
  rfl

variable (a : I.subscheme ⟶ Y) (b : J.subscheme ⟶ Y)
  (hab : leftPart I J ≫ a = rightPart I J ≫ b) (d : X.carrier ⟶ Y.carrier)
  (ha : I.subschemeι.base ≫ d = a.base) (hb : J.subschemeι.base ≫ d = b.base)

include hab in
private theorem onSections_compat (U : Y.Opens) :
    onSections I.subschemeι a d ha U ≫
        idealSheafClosedInclusion_app (le_sup_left : I ≤ I ⊔ J) ((Opens.map d).obj U) =
      onSections J.subschemeι b d hb U ≫
        idealSheafClosedInclusion_app (le_sup_right : J ≤ I ⊔ J) ((Opens.map d).obj U) := by
  unfold onSections idealSheafClosedInclusion_app
  rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
  exact sameAppLE hab _ _ _ _

private abbrev sectionSquare (hIJ : I ⊓ J = ⊥) (U : Y.Opens) :=
  closedUnion_sections_isPullback I J hIJ ((Opens.map d).obj U)

private def sectionDesc (hIJ : I ⊓ J = ⊥) (U : Y.Opens) :
    Γ(Y, U) ⟶ Γ(X, (Opens.map d).obj U) :=
  (sectionSquare I J d hIJ U).lift (onSections I.subschemeι a d ha U)
    (onSections J.subschemeι b d hb U) (onSections_compat I J a b hab d ha hb U)

@[reassoc] private theorem sectionDesc_fst (hIJ : I ⊓ J = ⊥) (U : Y.Opens) :
    sectionDesc I J a b hab d ha hb hIJ U ≫ I.subschemeι.app ((Opens.map d).obj U) =
      onSections I.subschemeι a d ha U := (sectionSquare I J d hIJ U).lift_fst _ _ _

@[reassoc] private theorem sectionDesc_snd (hIJ : I ⊓ J = ⊥) (U : Y.Opens) :
    sectionDesc I J a b hab d ha hb hIJ U ≫ J.subschemeι.app ((Opens.map d).obj U) =
      onSections J.subschemeι b d hb U := (sectionSquare I J d hIJ U).lift_snd _ _ _

private def sectionHom (hIJ : I ⊓ J = ⊥) :
    Y.presheaf ⟶ (TopCat.Presheaf.pushforward CommRingCat d).obj X.presheaf where
  app U := sectionDesc I J a b hab d ha hb hIJ U.unop
  naturality U V f := by
    change Y.presheaf.map f ≫ sectionDesc I J a b hab d ha hb hIJ V.unop =
      sectionDesc I J a b hab d ha hb hIJ U.unop ≫ X.presheaf.map ((Opens.map d).op.map f)
    apply (sectionSquare I J d hIJ V.unop).hom_ext
    · rw [Category.assoc, sectionDesc_fst, Category.assoc, I.subschemeι.naturality,
        sectionDesc_fst_assoc]
      unfold onSections
      rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]
    · rw [Category.assoc, sectionDesc_snd, Category.assoc, J.subschemeι.naturality,
        sectionDesc_snd_assoc]
      unfold onSections
      rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]

include hab ha hb in
/-- The actual compatible maps from the closed parts extend to a
morphism of presheafed spaces with the specified underlying continuous map. -/
theorem closedUnion_exists_presheafedSpaceHom (hIJ : I ⊓ J = ⊥) :
    ∃ g : X.toPresheafedSpace ⟶ Y.toPresheafedSpace, g.base = d ∧
      I.subschemeι.toPshHom ≫ g = a.toPshHom ∧ J.subschemeι.toPshHom ≫ g = b.toPshHom := by
  let g : X.toPresheafedSpace ⟶ Y.toPresheafedSpace :=
    ⟨d, sectionHom I J a b hab d ha hb hIJ⟩
  refine ⟨g, rfl, ?_, ?_⟩
  · apply PresheafedSpace.ext _ _ ha
    apply NatTrans.ext
    funext U
    change (sectionDesc I J a b hab d ha hb hIJ U.unop ≫
        I.subschemeι.app ((Opens.map d).obj U.unop)) ≫ _ = a.app U.unop
    rw [sectionDesc_fst]
    unfold onSections
    simp only [Functor.whiskerRight_app, eqToHom_app]
    rw [Scheme.Hom.appLE_map]
    exact a.appLE_eq_app
  · apply PresheafedSpace.ext _ _ hb
    apply NatTrans.ext
    funext U
    change (sectionDesc I J a b hab d ha hb hIJ U.unop ≫
        J.subschemeι.app ((Opens.map d).obj U.unop)) ≫ _ = b.app U.unop
    rw [sectionDesc_snd]
    unfold onSections
    simp only [Functor.whiskerRight_app, eqToHom_app]
    rw [Scheme.Hom.appLE_map]
    exact b.appLE_eq_app

/-- Maps of presheafed spaces over the same continuous map are determined
by their restrictions to the two actual closed parts. -/
theorem closedUnion_presheafedSpaceHom_ext (hIJ : I ⊓ J = ⊥)
    (u v : X.toPresheafedSpace ⟶ Y.toPresheafedSpace) (hbase : u.base = v.base)
    (hI : I.subschemeι.toPshHom ≫ u = I.subschemeι.toPshHom ≫ v)
    (hJ : J.subschemeι.toPshHom ≫ u = J.subschemeι.toPshHom ≫ v) : u = v := by
  rcases u with ⟨p, u⟩
  rcases v with ⟨q, v⟩
  dsimp only at hbase
  subst q
  congr 1
  apply NatTrans.ext
  funext U
  apply (closedUnion_sections_isPullback I J hIJ ((Opens.map p).obj U.unop)).hom_ext
  · have h := PresheafedSpace.congr_app hI U
    simp only [PresheafedSpace.comp_c_app, eqToHom_refl, I.subscheme.presheaf.map_id] at h
    exact h.trans (Category.comp_id _)
  · have h := PresheafedSpace.congr_app hJ U
    simp only [PresheafedSpace.comp_c_app, eqToHom_refl, J.subscheme.presheaf.map_id] at h
    exact h.trans (Category.comp_id _)

end WP.AlgebraicGeometry.MarkedCurves
