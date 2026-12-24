import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionProjGeneratedCover
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOnePositiveGenerationFlatDescent

/-! Actual positive generation descends from a surjective flat scalar
change, including from the algebraic closure of a residue field. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R K : Type} [CommRing R] [CommRing K] [Algebra R K] [Module.Flat R K]
    {X Y : Scheme.{0}} {M : X.Modules} {ι : Type}
    {q : X ⟶ Spec (CommRingCat.of R)} [QuasiCompact q] [IsSeparated q]
    {p : Y ⟶ Spec (CommRingCat.of K)} {f : Y ⟶ X}
    (H : IsPullback f p q (Spec.map (CommRingCat.ofHom (algebraMap R K))))
    (O : ι → X.Opens)
    (F : ∀ i, M.over (O i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O i)))

private abbrev u (i j : ι) : Γ(X, O i ⊓ O j) := actualOpenFrameTransition O F i j
private abbrev V (i : ι) := f ⁻¹ᵁ O i
private abbrev v := actualZariskiGluedLine_restrictTransition O (u O F) f

include H in
/-- An actual positive cover on the flat changed scheme gives one on
the original scheme by descent of pointwise nonvanishing. -/
theorem actualRankOneGeneratedOpen_eq_top_of_surjectiveFlatBaseChange
    (hO : iSup O = ⊤) (hSurj : Function.Surjective f)
    (hGen : actualZariskiLineSectionProj_hasPositiveCover (V (f := f) O) (v (f := f) O F)) :
    actualZariskiLineSectionProj_generatedOpen O (u O F) = ⊤ := by
  apply (actualZariskiLineSectionProj_generatedOpen_eq_top_iff O (u O F)).mpr
  intro x
  obtain ⟨y, rfl⟩ := hSurj x
  obtain ⟨d, hd, t, i, hi⟩ := hGen y
  have ht : y ∈ actualZariskiLinePowerSections_nonvanishing (V (f := f) O) (v (f := f) O F) t :=
    (le_iSup (actualZariskiLinePowerSections_chartOpen (V (f := f) O) (v (f := f) O F) t) i) hi
  obtain ⟨s, hs⟩ := actualRankOnePowerSections_exists_nonvanishing_of_flatBaseChange H O F hO t ht
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hs
  exact ⟨d, hd, s, j, hj⟩

end WP.AlgebraicGeometry.MarkedCurves
