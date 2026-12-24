import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedModelAffinePrestableOpen
import Papers.WP.Proof.AlgebraicGeometry.ActualStableScalarGenericFieldFamily
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! An integral affine base yields an actual finite-type original
coefficient model with a pointed prestable principal open and the stable
geometric generic fibre of exactly that same model. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

open ActualFiniteCoefficientStage

private abbrev coefficient (R : Type) [CommRing R] [Algebra ℂ R] (w : Finset R) :=
  affineFiniteCoefficientAlgebra ℂ R w

private abbrev geometricGenericField (R : Type) [CommRing R] [IsDomain R] [Algebra ℂ R]
    (w : Finset R) :=
  AlgebraicClosure (FractionRing (coefficient R w))

private abbrev geometricGenericMap (R : Type) [CommRing R] [IsDomain R] [Algebra ℂ R]
    (w : Finset R) :
    Spec (CommRingCat.of (geometricGenericField R w)) ⟶ stageSpec ℂ R w :=
  Spec.map (CommRingCat.ofHom (algebraMap (coefficient R w) (geometricGenericField R w)))

set_option maxHeartbeats 1900000 in
-- The same coefficient model and ordered marking maps are used for all three comparisons.
/-- The original stable family over an integral complex algebra is the
exact scalar extension of a finite-type marked coefficient model with an
actual pointed prestable principal open and an actual stable geometric
generic fibre, with their original schemes and ordered sections. -/
theorem exists_actualIntegralStableMarkedCoefficient_prestableAndGeneric
    (R : Type) [CommRing R] [IsDomain R] [Algebra ℂ R] {g n : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g (n + 1)) :
    ∃ (w : Finset R) (Z : Scheme.{0}) (p : Z ⟶ stageSpec ℂ R w)
      (E : F.prestable.curve ≅ pullback (baseMap ℂ R w) p)
      (m : Fin (n + 1) → (stageSpec ℂ R w ⟶ Z)),
      IsProper p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ HasActualNodalFieldFibres p ∧
      E.hom ≫ pullback.fst (baseMap ℂ R w) p = F.prestable.projection ∧
      (∀ j, F.prestable.marks j ≫ E.hom ≫ pullback.snd (baseMap ℂ R w) p =
        baseMap ℂ R w ≫ m j) ∧
      (∃ c : coefficient R w, c ≠ 0 ∧
        let f := Spec.map (CommRingCat.ofHom (algebraMap (coefficient R w) (Localization.Away c)))
        ∃ (G : PointedPrestableFamily (Spec (CommRingCat.of (Localization.Away c))) g (n + 1))
          (I : G.curve ≅ pullback f p), I.hom ≫ pullback.fst f p = G.projection ∧
            ∀ j, G.marks j ≫ I.hom ≫ pullback.snd f p = f ≫ m j) ∧
      (let a := geometricGenericMap R w
       ∃ (H : StableMarkedCurveFamily (Spec (CommRingCat.of (geometricGenericField R w))) g (n + 1))
         (J : H.prestable.curve ≅ pullback p a), J.hom ≫ pullback.snd p a = H.prestable.projection ∧
           ∀ j, H.prestable.marks j ≫ J.hom ≫ pullback.fst p a = a ≫ m j) := by
  obtain ⟨w, Z, p, E, m, hFlat, hFP, hProper, hp, _, hE, hm, hRead, hD, hSm⟩ :=
    exists_actualStableMarkedCurveFlatNodalSmoothMarksProperFiniteCoefficientModel R F
  let : Flat p := hFlat
  let : IsProper p := hProper
  let : LocallyOfFinitePresentation p := hFP
  let A := coefficient R w
  let K := FractionRing A
  let L := geometricGenericField R w
  let : IsNoetherianRing A := affineFiniteCoefficientAlgebra_isNoetherian ℂ R w
  let b := Spec.map (CommRingCat.ofHom (algebraMap ℂ A))
  have hAR : Function.Injective (algebraMap A R) := Subtype.val_injective
  have hAL : Function.Injective (algebraMap A L) := by
    rw [IsScalarTower.algebraMap_eq A K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective A K)
  refine ⟨w, Z, p, E, m, hProper, hFlat, hFP, hp, hE, hRead, ?_, ?_⟩
  · exact exists_actualStableScalarPointedModel_prestableAway A K L b F hAR
      p hp E hE m hm hD hSm
  · let H := actualStableScalarModel_genericFieldFamily F hAR hAL p hp E hE m hm hRead hD hSm
    exact ⟨H, actualStableScalarModel_genericFieldFamily_comparison F hAR hAL
      p hp E hE m hm hRead hD hSm⟩

end WP.AlgebraicGeometry.MarkedCurves
