import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalGeneratedCover
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalNativeH1
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalSectionRingFromGeneration
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineSectionProjGeneratedImage

/-! The original unmarked canonical section algebra over a Noetherian
local complex base has finite type in genus at least two. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Algebra ℂ R]
    {g m : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g 1)

private abbrev X := F.prestable.curve
private abbrev q := F.prestable.projection
private abbrev L := actualStableCanonicalModuleLine_arbitraryBase F

variable (O : Fin m → (X F).Opens)
    (A : ∀ i, (L F).over (O i) ≅ SheafOfModules.unit ((X F).ringCatSheaf.over (O i)))

private abbrev u (i j : Fin m) : Γ(X F, O i ⊓ O j) := actualOpenFrameTransition O A i j

/-- Finite type of the original unmarked canonical section algebra in genus at least two. -/
theorem actualForgetOnlyMarkCanonicalSectionRing_finiteType_of_genusAtLeastTwo
    (hRange : 2 < 2 * g) (hO : iSup O = ⊤) (hAff : ∀ i, IsAffineOpen (O i)) :
    Algebra.FiniteType R (actualAffineSectionRing (q F) O (u F O A)) :=
  actualForgetOnlyMarkCanonicalSectionRing_finiteType_of_generation_and_vanishing F O A hO
    (actualForgetOnlyMarkCanonical_generatedOpen_eq_top F O A hO hAff hRange)
    (actualForgetOnlyMarkCanonicalPower_nativeH1_zero_of_genusAtLeastTwo F O A hRange hO hAff)

/-- The resulting canonical comparison has a proper schematic image
over the actual Noetherian local base. -/
theorem actualForgetOnlyMarkCanonical_generatedImage_isProper_noetherianLocal
    (hRange : 2 < 2 * g) (hO : iSup O = ⊤) (hAff : ∀ i, IsAffineOpen (O i)) :
    let a := actualAffineSectionProj_generatedMap O (u F O A) (q F)
      (fun i j => (actualOpenFrameTransition O A i j).isUnit)
    IsProper (a.imageι ≫
      gradedProjToCoefficients (actualAffineSectionRing_grade (q F) O (u F O A))) := by
  let : IsProper (q F) := F.prestable.proper
  let : Algebra.FiniteType R (actualAffineSectionRing (q F) O (u F O A)) :=
    actualForgetOnlyMarkCanonicalSectionRing_finiteType_of_genusAtLeastTwo F O A hRange hO hAff
  exact actualAffineSectionProj_generatedImage_isProper_of_sectionRing_finiteType
    (q F) O (u F O A) (fun i j => (actualOpenFrameTransition O A i j).isUnit)
    (actualForgetOnlyMarkCanonical_generatedOpen_eq_top F O A hO hAff hRange)

end WP.AlgebraicGeometry.MarkedCurves
