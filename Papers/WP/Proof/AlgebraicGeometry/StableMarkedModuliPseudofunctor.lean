import Papers.WP.Proof.AlgebraicGeometry.StableCartesianCoherentPasting
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete

/-! The contravariant family groupoid on the actual category of schemes. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Opposite CategoryTheory.Bicategory

namespace WP.AlgebraicGeometry.MarkedCurves

private abbrev Base := LocallyDiscrete Scheme.{0}ᵒᵖ

private def fibres (g n : ℕ) (S : Base) : Cat :=
  Cat.of (StableMarkedCurveFamily S.as.unop g n)

private def reindex (g n : ℕ) {S T : Base} (f : S ⟶ T) : fibres g n S ⟶ fibres g n T :=
  (cartesianStableFamilyFunctor f.as.unop).toCatHom

private def identityCompare (g n : ℕ) (S : Base) :
    reindex g n (𝟙 S) ≅ 𝟙 (fibres g n S) :=
  Cat.Hom.isoMk cartesianStableFamilyIdentity

private def compositionCompare (g n : ℕ) {S T U : Base} (f : S ⟶ T) (u : T ⟶ U) :
    reindex g n f ≫ reindex g n u ≅ reindex g n (f ≫ u) :=
  Cat.Hom.isoMk (cartesianStableFamilyComposition f.as.unop u.as.unop)

private theorem cat_eqToHom_app {A B : Cat} {F G : A ⟶ B} (h : F = G) (X : A) :
    (eqToHom h).toNatTrans.app X = eqToHom (congrArg (fun f : A ⟶ B => f.toFunctor.obj X) h) := by
  subst G
  rfl

private def reindexTwoCell (g n : ℕ) {S T : Base} {f u : S ⟶ T} (e : f ⟶ u) :
    reindex g n f ⟶ reindex g n u :=
  eqToHom (congrArg (reindex g n) (LocallyDiscrete.eq_of_hom e))

private theorem unit_inverse_from_composition {C : Type*} [Category* C] {X Y Z : C}
    (iso : X ≅ Z) (h : Y = Z) (f : X ⟶ Y)
    (hf : f ≫ eqToHom h = iso.hom) : eqToHom h.symm = iso.inv ≫ f := by
  apply (cancel_mono (eqToHom h)).mp
  simp [Category.assoc, hf]

private def stableFamilyLax (g n : ℕ) : Base ⥤ᴸ Cat where
  obj := fibres g n
  map := reindex g n
  map₂ := reindexTwoCell g n
  map₂_id _ := by simp [reindexTwoCell]
  map₂_comp _ _ := by simp [reindexTwoCell]
  mapId S := (identityCompare g n S).inv
  mapComp f u := (compositionCompare g n f u).hom
  mapComp_naturality_left e u := by
    obtain rfl := LocallyDiscrete.eq_of_hom e
    simp [reindexTwoCell]
  mapComp_naturality_right := by
    intro a b c f u w e
    obtain rfl := LocallyDiscrete.eq_of_hom e
    simp [reindexTwoCell]
  map₂_associator {S T U V} f u w := by
    apply Cat.Hom₂.ext
    ext F
    simp only [reindexTwoCell, Cat.Hom₂.comp_app, cat_eqToHom_app, Cat.whiskerRight_app,
      Cat.whiskerLeft_app, Cat.associator_hom_app, eqToHom_refl, Category.id_comp]
    exact (cartesianStableFamily_composition_associative F f.as.unop u.as.unop w.as.unop).symm
  map₂_leftUnitor {S T} f := by
    apply Cat.Hom₂.ext
    ext F
    simp only [reindexTwoCell, Cat.Hom₂.comp_app, cat_eqToHom_app, Cat.whiskerRight_app,
      Cat.leftUnitor_inv_app, eqToHom_refl, Category.id_comp]
    let E := (cartesianStableFamilyIdentity (S := S.as.unop) (g := g) (n := n)).app F
    exact unit_inverse_from_composition ((cartesianStableFamilyFunctor f.as.unop).mapIso E)
      (congrArg (cartesianStableFamily F) (Category.comp_id f.as.unop)) _
      (cartesianStableFamily_composition_identity_source F f.as.unop)
  map₂_rightUnitor {S T} f := by
    apply Cat.Hom₂.ext
    ext F
    simp only [reindexTwoCell, Cat.Hom₂.comp_app, cat_eqToHom_app, Cat.whiskerLeft_app,
      Cat.rightUnitor_inv_app, eqToHom_refl, Category.id_comp]
    let E := (cartesianStableFamilyIdentity (S := T.as.unop)).app (cartesianStableFamily F f.as.unop)
    exact unit_inverse_from_composition E
      (congrArg (cartesianStableFamily F) (Category.id_comp f.as.unop)) _
      (cartesianStableFamily_composition_identity_target F f.as.unop)

/-- Stable marked families define a contravariant pseudofunctor on schemes,
with each reindexing given by the actual Cartesian pullback. -/
def stableMarkedFamilyPseudofunctor (g n : ℕ) : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat :=
  Pseudofunctor.mkOfLax (stableFamilyLax g n) {
    mapIdIso := identityCompare g n
    mapCompIso := fun f u => (compositionCompare g n f u).symm
    mapIdIso_inv := rfl
    mapCompIso_inv _ _ := rfl
  }

end WP.AlgebraicGeometry.MarkedCurves
