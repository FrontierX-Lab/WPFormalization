import Papers.WP.Proof.Geometry.OriginalMarkedLogExtNativeResolutionWhole

/-! Restriction along actual open immersions has the same composition and
congruence comparisons as restriction defined by inverse image. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite
open WP.Geometry.ModuleHomSheaf.Pullback
open WP.Geometry.OriginalMarkedNativeNormalization.NativeSquareCoherence

namespace WP.AlgebraicGeometry

open Scheme.Modules

private theorem restrictFunctorCongr_rfl {X Y : Scheme.{0}} (f : X ⟶ Y) [IsOpenImmersion f] :
    restrictFunctorCongr (rfl : f = f) = Iso.refl (restrictFunctor f) := by
  apply Iso.ext
  apply NatTrans.ext
  funext M
  apply Scheme.Modules.hom_ext
  intro U
  simp only [restrictFunctorCongr_hom_app_app, eqToHom_refl, op_id, Iso.refl_hom,
    NatTrans.id_app, Scheme.Modules.Hom.id_app]
  exact M.presheaf.map_id _

/-- The actual inverse-image comparison respects an equality of original
open immersions. -/
theorem actualRestrictFunctorIsoPullback_congr {X Y : Scheme.{0}} {f g : X ⟶ Y}
    [IsOpenImmersion f] [IsOpenImmersion g] (h : f = g) :
    restrictFunctorCongr h ≪≫ restrictFunctorIsoPullback g =
      restrictFunctorIsoPullback f ≪≫ pullbackCongr h := by
  subst g
  rw [restrictFunctorCongr_rfl]
  change Iso.refl _ ≪≫ _ = _ ≪≫ Iso.refl _
  simp

/-- The actual iterated restriction isomorphism has pushforward composition
as its exact mate, measured on the original presheaf restriction maps. -/
theorem actualRestrictFunctorComp_hom_mate {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsOpenImmersion f] [IsOpenImmersion g] :
    conjugateEquiv ((restrictAdjunction g).comp (restrictAdjunction f))
      (restrictAdjunction (f ≫ g)) (restrictFunctorComp f g).hom = (pushforwardComp f g).hom := by
  apply conjugate_eq_of_unit
  intro M
  apply Scheme.Modules.hom_ext
  intro U
  simp only [Adjunction.comp_unit_app, Scheme.Modules.Hom.comp_app,
    restrictAdjunction_unit_app_app, pushforwardComp_hom_app_app]
  apply ConcreteCategory.hom_ext
  intro r
  have h₁ : g ''ᵁ (g ⁻¹ᵁ U) ≤ U := g.image_preimage_le U
  have h₂ : g ''ᵁ (f ''ᵁ (f ⁻¹ᵁ (g ⁻¹ᵁ U))) ≤ g ''ᵁ (g ⁻¹ᵁ U) :=
    g.image_mono (f.image_preimage_le (g ⁻¹ᵁ U))
  have h₀ : (f ≫ g) ''ᵁ ((f ≫ g) ⁻¹ᵁ U) ≤ U := (f ≫ g).image_preimage_le U
  have he : g ''ᵁ (f ''ᵁ (f ⁻¹ᵁ (g ⁻¹ᵁ U))) = (f ≫ g) ''ᵁ ((f ≫ g) ⁻¹ᵁ U) := by simp
  change M.presheaf.map (homOfLE h₂).op (M.presheaf.map (homOfLE h₁).op r) =
    M.presheaf.map (eqToHom he).op (M.presheaf.map (homOfLE h₀).op r)
  rw [← M.presheaf.map_comp_apply, ← M.presheaf.map_comp_apply]
  rfl

/-- Successive actual restrictions followed by the actual inverse-image
comparisons identify with the one comparison along the composite. -/
theorem actualRestrictFunctorIsoPullback_comp {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsOpenImmersion f] [IsOpenImmersion g] :
    restrictFunctorComp f g ≪≫
      Functor.isoWhiskerLeft (restrictFunctor g) (restrictFunctorIsoPullback f) ≪≫
      Functor.isoWhiskerRight (restrictFunctorIsoPullback g) (pullback f) ≪≫
      pullbackComp f g = restrictFunctorIsoPullback (f ≫ g) := by
  let a₀ := restrictAdjunction (f ≫ g)
  let a₁ := (restrictAdjunction g).comp (restrictAdjunction f)
  let a₂ := (restrictAdjunction g).comp (pullbackPushforwardAdjunction f)
  let a₃ := (pullbackPushforwardAdjunction g).comp (pullbackPushforwardAdjunction f)
  let a₄ := pullbackPushforwardAdjunction (f ≫ g)
  let e₁ := restrictFunctorComp f g
  let e₂ := Functor.isoWhiskerLeft (restrictFunctor g) (restrictFunctorIsoPullback f)
  let e₃ := Functor.isoWhiskerRight (restrictFunctorIsoPullback g) (pullback f)
  let e₄ := pullbackComp f g
  have h₁ : conjugateEquiv a₁ a₀ e₁.hom = (pushforwardComp f g).hom :=
    actualRestrictFunctorComp_hom_mate f g
  have h₂ : conjugateEquiv a₂ a₁ e₂.hom = 𝟙 _ := by
    change conjugateEquiv a₂ a₁
      (Functor.whiskerLeft (restrictFunctor g) (restrictFunctorIsoPullback f).hom) = _
    rw [conjugateEquiv_whiskerLeft, restrictPullback_hom_mate]
    simp
  have h₃ : conjugateEquiv a₃ a₂ e₃.hom = 𝟙 _ := by
    change conjugateEquiv a₃ a₂
      (Functor.whiskerRight (restrictFunctorIsoPullback g).hom (pullback f)) = _
    rw [conjugateEquiv_whiskerRight, restrictPullback_hom_mate]
    simp
  have h₄ : conjugateEquiv a₄ a₃ e₄.hom = (pushforwardComp f g).inv :=
    conjugate_inverse a₃ a₄ e₄.symm (pushforwardComp f g)
      (conjugateEquiv_pullbackComp_inv f g)
  apply Iso.ext
  apply (conjugateEquiv a₄ a₀).injective
  change conjugateEquiv a₄ a₀ (e₁.hom ≫ e₂.hom ≫ e₃.hom ≫ e₄.hom) =
    conjugateEquiv a₄ a₀ (restrictFunctorIsoPullback (f ≫ g)).hom
  rw [show e₁.hom ≫ e₂.hom ≫ e₃.hom ≫ e₄.hom =
    ((e₁.hom ≫ e₂.hom) ≫ e₃.hom) ≫ e₄.hom by simp only [Category.assoc]]
  rw [← conjugateEquiv_comp a₄ a₃ a₀, ← conjugateEquiv_comp a₃ a₂ a₀,
    ← conjugateEquiv_comp a₂ a₁ a₀, h₄, h₃, h₂, h₁, restrictPullback_hom_mate]
  simp

/-- Component form of the original inverse-image comparison along two
actual open immersions. -/
theorem actualRestrictFunctorIsoPullback_comp_app {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsOpenImmersion f] [IsOpenImmersion g] (M : Z.Modules) :
    (restrictFunctorComp f g).app M ≪≫ (restrictFunctorIsoPullback f).app (M.restrict g) ≪≫
      (pullback f).mapIso ((restrictFunctorIsoPullback g).app M) ≪≫ (pullbackComp f g).app M =
    (restrictFunctorIsoPullback (f ≫ g)).app M := by
  have h := congrArg (fun a => a.app M) (actualRestrictFunctorIsoPullback_comp f g)
  exact h

end WP.AlgebraicGeometry
