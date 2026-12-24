import Papers.WP.Proof.AlgebraicGeometry.ActualUniversalSectionExpansionOverBase

/-! Cartesian transport of the expansion over a genuine section, including nodal choices. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S : Scheme.{0}} [IsLocallyNoetherian S] [S.IsSeparated] {g : ℕ}
    (F : StableMarkedCurveFamily S g 0) (s : S ⟶ F.prestable.curve)
    (hs : s ≫ F.prestable.projection = 𝟙 S)

private abbrev p := F.prestable.projection
private abbrev E := actualMarkedFamilyOfUniversalSection F s
private abbrev q := (E F s).prestable.projection

include hs in
/-- The contraction with target the original family has the same geometric
properties as the universal contraction along the chosen point. -/
theorem actualUniversalExpansionToOriginal_geometry :
    IsProper (actualUniversalExpansionToOriginal F s) ∧
      Surjective (actualUniversalExpansionToOriginal F s) ∧
      GeometricallyConnected (actualUniversalExpansionToOriginal F s) := by
  let _ : IsIso (s ≫ p F) := by rw [show s ≫ p F = 𝟙 S from hs]; infer_instance
  let e := (iteratedPullbackIso (p F) (p F) s).hom ≫ pullback.fst (p F) (s ≫ p F)
  let _ : IsIso e := by unfold e; infer_instance
  have he : actualUniversalExpansionToOriginal F s =
      actualPullbackUniversalSectionContraction F s ≫ e := Category.assoc _ _ _
  have H : IsPullback (𝟙 _) (actualUniversalExpansionToOriginal F s)
      (actualPullbackUniversalSectionContraction F s) (inv e) := by
    refine IsPullback.of_horiz_isIso ⟨?_⟩
    rw [Category.id_comp, he, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  obtain ⟨h₁, h₂, h₃⟩ := actualPullbackUniversalSectionContraction_geometry F s
  exact ⟨MorphismProperty.of_isPullback (P := @IsProper) H h₁,
    MorphismProperty.of_isPullback (P := @Surjective) H h₂,
    MorphismProperty.of_isPullback (P := @GeometricallyConnected) H h₃⟩

variable {T : Scheme.{0}} (y : T ⟶ S)

/-- The contraction on the two pulled-back curves over an arbitrary test scheme. -/
def actualUniversalExpansionBaseChange : pullback (q F s) y ⟶ pullback (p F) y :=
  pullback.lift (pullback.fst (q F s) y ≫ actualUniversalExpansionToOriginal F s)
    (pullback.snd (q F s) y) (by
      rw [Category.assoc, actualUniversalExpansionToOriginal_over F s hs]
      exact pullback.condition)

/-- The square with the original contraction is Cartesian over the total spaces. -/
theorem actualUniversalExpansionBaseChange_isPullback :
    IsPullback (pullback.fst (q F s) y) (actualUniversalExpansionBaseChange F s hs y)
      (actualUniversalExpansionToOriginal F s) (pullback.fst (p F) y) := by
  refine IsPullback.of_bot ?_ (pullback.lift_fst _ _ _).symm
    (IsPullback.of_hasPullback (p F) y)
  rw [actualUniversalExpansionBaseChange, pullback.lift_snd,
    actualUniversalExpansionToOriginal_over F s hs]
  exact IsPullback.of_hasPullback (q F s) y

/-- The geometric properties persist without any flatness condition on the test. -/
theorem actualUniversalExpansionBaseChange_geometry :
    IsProper (actualUniversalExpansionBaseChange F s hs y) ∧
      Surjective (actualUniversalExpansionBaseChange F s hs y) ∧
      GeometricallyConnected (actualUniversalExpansionBaseChange F s hs y) := by
  have H := actualUniversalExpansionBaseChange_isPullback F s hs y
  obtain ⟨h₁, h₂, h₃⟩ := actualUniversalExpansionToOriginal_geometry F s hs
  exact ⟨MorphismProperty.of_isPullback (P := @IsProper) H h₁,
    MorphismProperty.of_isPullback (P := @Surjective) H h₂,
    MorphismProperty.of_isPullback (P := @GeometricallyConnected) H h₃⟩

/-- The expanded marking maps to the original section after the same base change. -/
theorem actualUniversalExpansionBaseChange_mark :
    cartesianMarks (q F s) y (E F s).prestable.marks (E F s).prestable.section_eq 0 ≫
        actualUniversalExpansionBaseChange F s hs y =
      actualContractionBaseChangedMark (p F) s hs y := by
  apply pullback.hom_ext
  · rw [Category.assoc, actualUniversalExpansionBaseChange, pullback.lift_fst,
      actualContractionBaseChangedMark, pullback.lift_fst, ← Category.assoc,
      cartesianMarks_fst, Category.assoc, actualUniversalExpansionToOriginal_mark]
  · rw [Category.assoc, actualUniversalExpansionBaseChange, pullback.lift_snd,
      actualContractionBaseChangedMark, pullback.lift_snd, cartesianMarks_snd]

end WP.AlgebraicGeometry.MarkedCurves
