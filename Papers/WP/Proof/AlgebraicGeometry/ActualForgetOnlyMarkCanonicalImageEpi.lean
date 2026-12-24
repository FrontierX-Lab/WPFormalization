import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalSheafQuotient

/-! Uniqueness of morphisms out of the original canonical image follows from
its actual quotient map and the injectivity of its original section maps. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Topology
open WP.AlgebraicGeometry WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

private theorem sheafedSpace_epi_of_sections {X Y : SheafedSpace CommRingCat.{0}} (f : X ⟶ Y)
    (hBase : Function.Surjective f.hom.base) (hSections : ∀ U, Mono (f.hom.c.app U)) : Epi f := by
  constructor
  intro Z ⟨g, gc⟩ ⟨h, hc⟩ he
  apply_fun InducedCategory.Hom.hom at he
  obtain rfl : g = h := ConcreteCategory.hom_ext _ _ fun y => by
    obtain ⟨x, rfl⟩ := hBase y
    simpa using congr(($he).base.hom x)
  have heq : gc = hc := by
    ext U : 1
    let V := op ((Opens.map g).obj U)
    let r := f.hom.c.app V
    let _ : Mono r := hSections V
    have eq := PresheafedSpace.congr_app he (op U)
    have eq' : gc.app (op U) ≫ r = (hc.app (op U) ≫ r) ≫ X.presheaf.map (𝟙 _) := eq
    rw [CategoryTheory.Functor.map_id] at eq'
    exact (cancel_mono r).mp (eq'.trans (Category.comp_id (hc.app (op U) ≫ r)))
  subst hc
  rfl

/-- Surjectivity and injectivity on every original open section give categorical cancellation. -/
theorem actualScheme_epi_of_surjective_of_app_injective {X Y : Scheme.{0}} (f : X ⟶ Y)
    (hBase : Function.Surjective f) (hSections : ∀ U, Function.Injective (f.app U)) : Epi f := by
  apply Functor.epi_of_epi_map Scheme.forgetToLocallyRingedSpace
  apply Functor.epi_of_epi_map LocallyRingedSpace.forgetToSheafedSpace
  apply sheafedSpace_epi_of_sections _ hBase
  intro U
  exact ConcreteCategory.mono_of_injective _ (hSections (unop U))

variable {R : Type} [CommRing R] [IsNoetherianRing R] [Algebra ℂ R] {g m : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g 1)
    (O : Fin m → F.prestable.curve.Opens)
    (A : ∀ i, (actualStableCanonicalModuleLine_arbitraryBase F).over (O i) ≅
      SheafOfModules.unit (F.prestable.curve.ringCatSheaf.over (O i)))

/-- The original comparison to the canonical kernel image is an epimorphism. -/
theorem actualForgetOnlyMarkCanonical_globalImageMap_epi
    (hO : iSup O = ⊤) (hAff : ∀ i, IsAffineOpen (O i)) (hRange : 2 < 2 * g) :
    Epi (actualForgetOnlyMarkCanonical_globalImageMap F O A hO hAff hRange) := by
  obtain ⟨hBase, hSection⟩ :=
    actualForgetOnlyMarkCanonical_globalImageMap_isSheafQuotient F O A hO hAff hRange
  apply actualScheme_epi_of_surjective_of_app_injective _ hBase.surjective
  intro U
  let _ := hSection U
  exact (ConcreteCategory.bijective_of_isIso _).injective

end WP.AlgebraicGeometry.MarkedCurves
