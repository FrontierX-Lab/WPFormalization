import Papers.WP.Proof.Geometry.ActualModuleHomPullbackHorizontal

/-! Composition of the independently defined actual module-Hom
inverse-image comparison. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace WP.Geometry.ModuleHomSheaf.Pullback

open Scheme.Modules

variable {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (M N : Z.Modules)

private abbrev homCompositionIso :=
  homIso X ((pullbackComp f g).app M) ((pullbackComp f g).app N)

/-- The actual coefficient of a local module-Hom section composes
under the original inverse-image comparisons. -/
theorem localPullSection_horizontal (U : Z.Opens) (φ : HomSection Z M N U) :
    localPullSection (f ≫ g) M N U φ =
    ((pullbackComp f g).inv.app M).over ((f ≫ g) ⁻¹ᵁ U) ≫
      localPullSection f ((pullback g).obj M) ((pullback g).obj N) (g ⁻¹ᵁ U)
        (localPullSection g M N U φ) ≫
      ((pullbackComp f g).hom.app N).over ((f ≫ g) ⁻¹ᵁ U) := by
  apply (homSectionSchemeEquiv X _ _ ((f ≫ g) ⁻¹ᵁ U)).injective
  rw [localPullSection_whole (f ≫ g), homSectionSchemeEquiv_mapHom]
  let Mg := (pullback g).obj M
  let Ng := (pullback g).obj N
  let W := (f ≫ g) ⁻¹ᵁ U
  have hf : homSectionSchemeEquiv X ((pullback g ⋙ pullback f).obj M)
      ((pullback f).obj Ng) W
      (localPullSection f Mg Ng (g ⁻¹ᵁ U) (localPullSection g M N U φ)) =
    localPullSchemeMap f Mg Ng (g ⁻¹ᵁ U)
      (homSectionSchemeEquiv Y Mg Ng (g ⁻¹ᵁ U) (localPullSection g M N U φ)) :=
    localPullSection_whole f Mg Ng (g ⁻¹ᵁ U) (localPullSection g M N U φ)
  rw [hf, localPullSection_whole g]
  exact localPullSchemeMap_horizontal f g M N U _

set_option maxHeartbeats 520000 in
-- The actual Hom coefficient equality is checked on one original open at a time.
private theorem coefficientMap_horizontal :
    coefficientMap (f ≫ g) M N =
      coefficientMap g M N ≫
        (pushforward g).map (coefficientMap f ((pullback g).obj M) ((pullback g).obj N) ≫
          (pushforward f).map (homCompositionIso f g M N).hom) ≫
        (pushforwardComp f g).hom.app _ := by
  apply Scheme.Modules.hom_ext
  intro U
  apply ConcreteCategory.hom_ext
  intro φ
  exact localPullSection_horizontal f g M N U φ

private theorem homEquiv_comp_conjugate {C D : Type*} [Category* C] [Category* D]
    {L₁ L₂ : C ⥤ D} {R₁ R₂ : D ⥤ C}
    (a : L₁ ⊣ R₁) (b : L₂ ⊣ R₂) (α : L₂ ⟶ L₁)
    {M : C} {N : D} (t : L₁.obj M ⟶ N) :
    b.homEquiv M N (α.app M ≫ t) =
      a.homEquiv M N t ≫ (conjugateEquiv a b α).app N := by
  simp only [Adjunction.homEquiv_unit]
  rw [Functor.map_comp, ← Category.assoc, ← unit_conjugateEquiv, Category.assoc,
    ← (conjugateEquiv a b α).naturality t, Category.assoc]

set_option maxHeartbeats 650000 in
-- Applying the actual composite adjunction reduces to the proved comparison on coefficients.
/-- The actual inverse-image map of the genuine module Hom sheaf composes
under the stock module inverse-image isomorphisms. -/
theorem comparison_horizontal :
    comparison (f ≫ g) M N =
      (pullbackComp f g).inv.app (homSheaf Z M N) ≫ (pullback f).map (comparison g M N) ≫
      comparison f ((pullback g).obj M) ((pullback g).obj N) ≫
        (homIso X ((pullbackComp f g).app M) ((pullbackComp f g).app N)).hom := by
  let a := pullbackPushforwardAdjunction g
  let b := pullbackPushforwardAdjunction f
  let c := pullbackPushforwardAdjunction (f ≫ g)
  let H := homSheaf Z M N
  let H₁ := homSheaf Y ((pullback g).obj M) ((pullback g).obj N)
  let H₂ := homSheaf X ((pullback (f ≫ g)).obj M) ((pullback (f ≫ g)).obj N)
  let e := homCompositionIso f g M N
  apply (c.homEquiv H H₂).injective
  rw [homEquiv_comp_conjugate (a.comp b) c, conjugateEquiv_pullbackComp_inv]
  change c.homEquiv H H₂ (comparison (f ≫ g) M N) =
    a.homEquiv H _ (b.homEquiv _ H₂ ((pullback f).map (comparison g M N) ≫
        comparison f ((pullback g).obj M) ((pullback g).obj N) ≫ e.hom)) ≫
      (pushforwardComp f g).hom.app H₂
  rw [b.homEquiv_naturality_left, a.homEquiv_naturality_right,
    b.homEquiv_naturality_right, comparison_adjunction, comparison_adjunction,
    comparison_adjunction]
  exact coefficientMap_horizontal f g M N

end WP.Geometry.ModuleHomSheaf.Pullback
