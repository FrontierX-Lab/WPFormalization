import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalGluedFlatReduced

/-! The point of the unmarked canonical image defined by the original marked section.
The point can lie at a node, so no smoothness of the image section is assumed. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S : Scheme.{0}} [IsLocallyNoetherian S] {g : ℕ}
    (s : S ⟶ Spec (CommRingCat.of ℂ)) (F : StableMarkedCurveFamily S g 1) (h : 2 < 2 * g)

private abbrev c := actualForgetOnlyMarkCanonicalAffineGluedComparison s F h
private abbrev q := actualForgetOnlyMarkCanonicalAffineGluedProjection s F h
private abbrev p := F.prestable.projection

/-- The forgotten point on the glued image, including the image of a contracted bridge. -/
def actualForgetOnlyMarkContractedSection : S ⟶ actualForgetOnlyMarkCanonicalAffineGlued s F h :=
  F.prestable.marks 0 ≫ c s F h

theorem actualForgetOnlyMarkContractedSection_over :
    actualForgetOnlyMarkContractedSection s F h ≫ q s F h = 𝟙 S := by
  rw [actualForgetOnlyMarkContractedSection, Category.assoc,
    actualForgetOnlyMarkCanonicalAffineGluedComparison_over, F.prestable.section_eq]

theorem actualForgetOnlyMarkContractedSection_closed :
    IsClosedImmersion (actualForgetOnlyMarkContractedSection s F h) := by
  let _ : IsSeparated (q s F h) := actualForgetOnlyMarkCanonicalGlued_separated s F h
  let _ : IsClosedImmersion (actualForgetOnlyMarkContractedSection s F h ≫ q s F h) := by
    rw [actualForgetOnlyMarkContractedSection_over]
    infer_instance
  exact IsClosedImmersion.of_comp _ (q s F h)

variable {T : Scheme.{0}} (y : T ⟶ S)

/-- Compare the actual source and target over an arbitrary test scheme. -/
def actualForgetOnlyMarkPulledComparison :
    pullback (p F) y ⟶ pullback (q s F h) y :=
  pullback.lift (pullback.fst (p F) y ≫ c s F h) (pullback.snd (p F) y) (by
    rw [Category.assoc, actualForgetOnlyMarkCanonicalAffineGluedComparison_over]
    exact pullback.condition)

private theorem square :
    IsPullback (pullback.fst (p F) y) (actualForgetOnlyMarkPulledComparison s F h y)
      (c s F h) (pullback.fst (q s F h) y) := by
  refine IsPullback.of_bot ?_ (pullback.lift_fst _ _ _).symm
    (IsPullback.of_hasPullback (q s F h) y)
  rw [actualForgetOnlyMarkPulledComparison, pullback.lift_snd,
    actualForgetOnlyMarkCanonicalAffineGluedComparison_over]
  exact IsPullback.of_hasPullback (p F) y

/-- Properness and surjectivity refer to the same map used to transport the point. -/
theorem actualForgetOnlyMarkPulledComparison_properSurjective :
    IsProper (actualForgetOnlyMarkPulledComparison s F h y) ∧
      Surjective (actualForgetOnlyMarkPulledComparison s F h y) := by
  obtain ⟨hp, hs⟩ := actualForgetOnlyMarkCanonicalAffineGluedComparison_properSurjective s F h
  exact ⟨MorphismProperty.of_isPullback (P := @IsProper) (square s F h y) hp,
    MorphismProperty.of_isPullback (P := @Surjective) (square s F h y) hs⟩

/-- The original marked point and the contracted section have the same pullback
after comparison, even for a nonreduced test scheme. -/
theorem actualForgetOnlyMarkContractedSection_pullback :
    cartesianMarks (p F) y F.prestable.marks F.prestable.section_eq 0 ≫
        actualForgetOnlyMarkPulledComparison s F h y =
      pullback.lift (y ≫ actualForgetOnlyMarkContractedSection s F h) (𝟙 T)
        (by rw [Category.assoc, actualForgetOnlyMarkContractedSection_over,
          Category.comp_id, Category.id_comp]) := by
  apply pullback.hom_ext
  · rw [Category.assoc, actualForgetOnlyMarkPulledComparison, pullback.lift_fst,
      pullback.lift_fst, ← Category.assoc, cartesianMarks_fst, Category.assoc]
    rfl
  · rw [Category.assoc, actualForgetOnlyMarkPulledComparison, pullback.lift_snd,
      pullback.lift_snd, cartesianMarks_snd]

end WP.AlgebraicGeometry.MarkedCurves
