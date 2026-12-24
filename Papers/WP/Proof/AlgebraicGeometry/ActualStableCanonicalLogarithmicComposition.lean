import Papers.WP.Proof.AlgebraicGeometry.ActualStableCanonicalLogarithmicLine
import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedLogarithmicComposition

/-! Composition on the actual logarithmic line of the original stable
marked family under its actual scalar changes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] [IsLocallyNoetherian (Spec (CommRingCat.of R))]
  {g n : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)
  (S T : Type) [CommRing S] [CommRing T] [Algebra R S] [Algebra S T]
  [Algebra R T] [IsScalarTower R S T] [IsLocallyNoetherian (Spec (CommRingCat.of S))]
  [IsLocallyNoetherian (Spec (CommRingCat.of T))]

private abbrev scalarMap (R S : Type) [CommRing R] [CommRing S] [Algebra R S] :=
  Spec.map (CommRingCat.ofHom (algebraMap R S))

omit [IsLocallyNoetherian (Spec (CommRingCat.of R))]
  [IsLocallyNoetherian (Spec (CommRingCat.of S))]
  [IsLocallyNoetherian (Spec (CommRingCat.of T))] in
private theorem scalarMap_comp : scalarMap S T ≫ scalarMap R S = scalarMap R T := by
  change Spec.map (CommRingCat.ofHom (algebraMap S T)) ≫
    Spec.map (CommRingCat.ofHom (algebraMap R S)) = Spec.map (CommRingCat.ofHom (algebraMap R T))
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  ext r
  exact (IsScalarTower.algebraMap_apply R S T r).symm

set_option maxHeartbeats 650000 in
-- The actual marking ideal and canonical module each compose under the same marked associator.
/-- The actual logarithmic canonical line of a stable marked family
commutes with composing two affine scalar changes. -/
theorem actualStableCanonicalLogarithmicLine_baseChangeIso_comp :
    let f := scalarMap R S
    let u := scalarMap S T
    let v := scalarMap R T
    let F₁ := cartesianStableFamily F f
    let F₂ := cartesianStableFamily F₁ u
    let D := cartesianStableFamily F v
    let a : MarkedFamilyIso F₂.prestable.projection D.prestable.projection
      F₂.prestable.marks D.prestable.marks :=
      actualMarkedScalarPullbackCompIso (S := S) (T := T) F.prestable.projection
        F.prestable.marks F.prestable.section_eq
    (actualCanonicalModuleAtlasScalarCompositionPullback (S := S) (T := T)
      F.prestable.projection).app (actualStableCanonicalLogarithmicLine F) ≪≫
        (Scheme.Modules.pullback (pullback.fst F₁.prestable.projection u)).mapIso
          (actualStableCanonicalLogarithmicLine_baseChangeIso F f) ≪≫
        actualStableCanonicalLogarithmicLine_baseChangeIso F₁ u =
    (Scheme.Modules.pullback a.iso.hom).mapIso
      (actualStableCanonicalLogarithmicLine_baseChangeIso F v) ≪≫
      actualStableCanonicalLogarithmicLine_familyIso a := by
  intro f u v F₁ F₂ D a
  have hh : u ≫ f = v := scalarMap_comp (R := R) S T
  have ha : a.iso.hom ≫ pullback.fst F.prestable.projection v =
      pullback.fst F₁.prestable.projection u ≫ pullback.fst F.prestable.projection f :=
    actualAffineScalarPullbackCompIso_fst (S := S) (T := T) F.prestable.projection
  exact actualStableMarkedLogarithmicTwist_baseChangeIso_comp F f u v hh a ha
    (actualStableCanonicalModuleLine_baseChangeIso F f)
    (actualStableCanonicalModuleLine_baseChangeIso F₁ u)
    (actualStableCanonicalModuleLine_baseChangeIso F v)
    (actualStableCanonicalModuleLine_familyIso a)
    (actualStableCanonicalModuleLine_baseChangeIso_comp F S T)

end WP.AlgebraicGeometry.MarkedCurves
