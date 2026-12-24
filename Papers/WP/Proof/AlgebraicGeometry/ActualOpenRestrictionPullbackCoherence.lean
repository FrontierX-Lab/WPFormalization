import Papers.WP.Proof.Geometry.ModuleHomSheafPullback

/-! Restriction and pullback along actual open immersions give the
same original module paths through the stock composite comparisons. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor
open WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
  [IsOpenImmersion f] [IsOpenImmersion g]

private theorem restrictPullback_mate :
    conjugateEquiv (Scheme.Modules.pullbackPushforwardAdjunction f)
      (Scheme.Modules.restrictAdjunction f) (Scheme.Modules.restrictFunctorIsoPullback f).hom = 𝟙 _ := by
  apply conjugate_eq_of_unit
  intro M
  rw [NatTrans.id_app]
  have h := Adjunction.unit_leftAdjointUniq_hom_app
    (Scheme.Modules.restrictAdjunction f) (Scheme.Modules.pullbackPushforwardAdjunction f) M
  exact (Category.comp_id ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M)).trans h.symm

set_option maxRecDepth 2300 in
set_option maxHeartbeats 2150000 in
-- Both comparison chains are mates of the identity on the original pushforward.
/-- On actual open immersions, the restriction to pullback comparison
commutes with the genuine composite restriction and pullback maps. -/
theorem actualOpenRestrictionPullbackIso_comp :
    (Scheme.Modules.restrictFunctorComp f g).hom ≫
      whiskerRight (Scheme.Modules.restrictFunctorIsoPullback g).hom (Scheme.Modules.restrictFunctor f) ≫
      whiskerLeft (Scheme.Modules.pullback g) (Scheme.Modules.restrictFunctorIsoPullback f).hom ≫
      (Scheme.Modules.pullbackComp f g).hom = (Scheme.Modules.restrictFunctorIsoPullback (f ≫ g)).hom := by
  let r₀ := Scheme.Modules.restrictAdjunction (f ≫ g)
  let r₁ := Scheme.Modules.restrictAdjunction f
  let r₂ := Scheme.Modules.restrictAdjunction g
  let p₀ := Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g)
  let p₁ := Scheme.Modules.pullbackPushforwardAdjunction f
  let p₂ := Scheme.Modules.pullbackPushforwardAdjunction g
  let q₁ := Scheme.Modules.pushforward f
  let q₂ := Scheme.Modules.pushforward g
  let I := Scheme.Modules.pushforwardComp f g
  let ρ₁ := Scheme.Modules.restrictFunctorIsoPullback f
  let ρ₂ := Scheme.Modules.restrictFunctorIsoPullback g
  let B := Scheme.Modules.pullbackComp f g
  let A := Scheme.Modules.restrictFunctorComp f g
  apply (conjugateEquiv p₀ r₀).injective
  have hA : conjugateEquiv (r₂.comp r₁) r₀ A.hom = I.hom := restrictFunctorComp_mate f g
  have hB : conjugateEquiv p₀ (p₂.comp p₁) B.hom = I.inv :=
    conjugate_inverse (p₂.comp p₁) p₀ B.symm I (Scheme.Modules.conjugateEquiv_pullbackComp_inv f g)
  have h₁ : conjugateEquiv (p₂.comp p₁) (p₂.comp r₁)
      (whiskerLeft (Scheme.Modules.pullback g) ρ₁.hom) = 𝟙 (q₁ ⋙ q₂) := by
    rw [conjugateEquiv_whiskerLeft p₁ r₁ p₂, restrictPullback_mate]
    exact whiskerRight_id' q₂
  have h₂ : conjugateEquiv (p₂.comp r₁) (r₂.comp r₁)
      (whiskerRight ρ₂.hom (Scheme.Modules.restrictFunctor f)) = 𝟙 (q₁ ⋙ q₂) := by
    rw [conjugateEquiv_whiskerRight p₂ r₂ r₁, restrictPullback_mate]
    exact whiskerLeft_id' q₁
  rw [← conjugateEquiv_comp p₀ (r₂.comp r₁) r₀,
    ← conjugateEquiv_comp p₀ (p₂.comp r₁) (r₂.comp r₁),
    ← conjugateEquiv_comp p₀ (p₂.comp p₁) (p₂.comp r₁),
    hA, h₁, h₂, hB, restrictPullback_mate]
  calc
    _ = I.inv ≫ 𝟙 (q₁ ⋙ q₂) ≫ I.hom := congrArg (I.inv ≫ ·) (Category.id_comp _)
    _ = I.inv ≫ I.hom := congrArg (I.inv ≫ ·) (Category.id_comp _)
    _ = _ := I.inv_hom_id

/-- The same restriction to pullback comparison respects literal
scheme morphism equality. -/
theorem actualOpenRestrictionPullbackIso_congr {f g : X ⟶ Y}
    [IsOpenImmersion f] [IsOpenImmersion g] (h : f = g) :
    (Scheme.Modules.restrictFunctorCongr h).hom ≫
      (Scheme.Modules.restrictFunctorIsoPullback g).hom =
      (Scheme.Modules.restrictFunctorIsoPullback f).hom ≫ (Scheme.Modules.pullbackCongr h).hom := by
  subst g
  rw [restrictCongr_reflIso]
  change 𝟙 _ ≫ (Scheme.Modules.restrictFunctorIsoPullback f).hom =
    (Scheme.Modules.restrictFunctorIsoPullback f).hom ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]

end WP.AlgebraicGeometry.MarkedCurves
