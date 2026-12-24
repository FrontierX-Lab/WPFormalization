import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedConormalGenerator
import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedAffineGeneratorScale

/-! The chosen affine cotangent frame is the image of X/Y in the conormal. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

open WP.Geometry.Cohomology

open WP.Geometry.SectionConormal WP.Geometry.IntrinsicConormalMatching.Coherence

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.OneMarked

open WeierstrassProjective
open scoped WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
local notation "X₁" => Spec (CommRingCat.of (Polynomial ℂ))
open WP.Geometry.GlobalConormal WP.Geometry.SectionConormal.Comparison
open scoped TensorProduct
local notation:max "aff " R:max => Spec (CommRingCat.of R)

variable (R : Type) [CommRing R] (A B : R)

def infinityGenerator : RingHom.ker (infinityAugmentation R A B).toRingHom :=
  ⟨normalizedChartVariable R A B 1 0, normalizedMarkedEvaluation_variable R A B 0⟩

set_option maxHeartbeats 1200000 in
-- Read the coordinate in the actual conormal sheaf through the affine equivalence.
theorem parameter_section :
    sectionImage (sectionMap (infinityAugmentation R A B))
        (generator (infinityAugmentation R A B) (infinityGenerator R A B)) =
      (parameterIso R A B).inv := by
  let ε := infinityAugmentation R A B
  let x := infinityGenerator R A B
  let t := sectionImage (sectionMap ε) (generator ε x)
  let E := affineSectionConormalAssociatedIso ε
  let K := ModuleCat.of R (markedChartIdeal R A B).Cotangent
  let R₀ := CommRingCat.of R
  let X := Spec R₀
  let a : K ≅ ModuleCat.of R R := (markedCotangentLineEquiv R A B).toModuleIso
  let u := (tilde.adjunction (R := R₀)).unit
  apply (cancel_mono (parameterIso R A B).hom).mp
  rw [Iso.inv_hom_id]
  change t ≫ E.hom ≫ (tilde.functor R₀).map a.hom ≫ tildeSelf.hom = _
  rw [← Category.assoc]
  apply (actualGlobalUnitSectionEquiv _).injective
  rw [actualGlobalUnitSectionEquiv_apply, actualGlobalUnitSectionEquiv_apply]
  change tildeSelf.hom.app ⊤ (((tilde.functor R₀).map a.hom).app ⊤
    ((t ≫ E.hom).app ⊤ (1 : Γ(X, ⊤)))) = (1 : Γ(X, ⊤))
  have h : (t ≫ E.hom).app ⊤ (1 : Γ(X, ⊤)) = u.app K (markedCotangentParameter R A B) :=
    conormal_value ε x
  rw [h]
  have he := ConcreteCategory.congr_hom (u.naturality a.hom) (markedCotangentParameter R A B)
  change u.app (ModuleCat.of R R)
    (markedCotangentLineEquiv R A B (markedCotangentParameter R A B)) =
      ((tilde.functor R₀).map a.hom).app ⊤ (u.app K (markedCotangentParameter R A B)) at he
  rw [← he, markedCotangentLineEquiv_parameter]
  exact map_one (Scheme.ΓSpecIso R₀).inv.hom

end WP.AlgebraicGeometry.MarkedCurves.StableReal.OneMarked
