import Papers.WP.Proof.AlgebraicGeometry.ActualUniversalExpansionComparison

/-! Separate the exceptional section test from injectivity away from its support. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S : Scheme.{0}} [IsLocallyNoetherian S] [S.IsSeparated] {g : ℕ}
    (ground : S ⟶ Spec (CommRingCat.of ℂ)) (F : StableMarkedCurveFamily S g 0)
    (s : S ⟶ F.prestable.curve) (hs : s ≫ F.prestable.projection = 𝟙 S) (h : 2 < 2 * g)

private abbrev expanded := actualMarkedFamilyOfUniversalSection F s
local notation "imageCurve" =>
  actualForgetOnlyMarkCanonicalAffineGlued ground (expanded F s) h
local notation "imageMap" =>
  actualForgetOnlyMarkCanonicalAffineGluedComparison ground (expanded F s) h
local notation "imageProj" =>
  actualForgetOnlyMarkCanonicalAffineGluedProjection ground (expanded F s) h
local notation "originalMap" => actualUniversalExpansionToOriginal F s

private abbrev p := F.prestable.projection
private abbrev q := pullback.snd (p F) (p F)
private abbrev d := actualPullbackUniversalSectionContraction F s
private abbrev b := (iteratedPullbackIso (p F) (p F) s).hom ≫ pullback.fst (p F) (s ≫ p F)

include hs in
/-- Off the image of the original chosen section every point fibre is a singleton. -/
theorem actualUniversalExpansionToOriginal_off_section
    (x y : (expanded F s).prestable.curve) (he : originalMap x = originalMap y)
    (hx : originalMap x ∉ Set.range s) : x = y := by
  let _ : IsIso (s ≫ p F) := by rw [show s ≫ p F = 𝟙 S from hs]; infer_instance
  let _ : IsIso (b F s) := by unfold b; infer_instance
  have hc : originalMap = d F s ≫ b F s := Category.assoc _ _ _
  have hxy : d F s x = d F s y := by
    rw [hc] at he
    exact (b F s).homeomorph.injective he
  have hm : actualPullbackUniversalOriginalSection F s ≫ b F s = s := by
    rw [← actualPullbackUniversalSectionContraction_mark, Category.assoc,
      ← show originalMap = actualPullbackUniversalSectionContraction F s ≫ b F s from hc]
    exact actualUniversalExpansionToOriginal_mark F s
  let V := pullback.fst (q F) s ⁻¹ᵁ markingSupportComplement (pullback.diagonal (p F)).ker
  have hV : d F s x ∈ V := by
    intro h'
    obtain ⟨t, ht⟩ := (actualPullbackUniversalOriginalSection_mem_support_iff F s _).mp h'
    apply hx
    refine ⟨t, ?_⟩
    have e := congrArg (fun f : S ⟶ F.prestable.curve => f t) hm
    rw [hc]
    exact e.symm.trans (congrArg (fun z => b F s z) ht)
  let _ : IsIso (d F s ∣_ V) := actualPullbackUniversalSectionContraction_off_mark_isIso F s
  exact actualContraction_eq_of_chart_iso (isPullback_morphismRestrict (d F s) V).flip x y
    ⟨_, hV⟩ rfl hxy.symm

private abbrev pr := (expanded F s).prestable.projection
private abbrev pt := (expanded F s).prestable.marks 0
local notation "πE" => pr F s
local notation "markE" => pt F s

include hs in
/-- It suffices and is necessary that stabilization separate every point off
the chosen section and map the whole exceptional fibre to the image of the mark. -/
theorem actualUniversalExpansionComparison_exceptional_iff :
    (∃! e : imageCurve ≅ F.prestable.curve,
      imageMap ≫ e.hom = originalMap ∧ e.hom ≫ F.prestable.projection = imageProj ∧
      (markE ≫ imageMap) ≫ e.hom = s) ↔
    (∀ x y, originalMap x ∉ Set.range s → imageMap x = imageMap y → x = y) ∧
    (∀ x, originalMap x ∈ Set.range s → imageMap x = imageMap (markE (πE x))) := by
  have ho (x : (expanded F s).prestable.curve) : p F (originalMap x) = πE x :=
    congrArg (fun f : (expanded F s).prestable.curve ⟶ S => f x)
      (actualUniversalExpansionToOriginal_over F s hs)
  have hc (x : (expanded F s).prestable.curve) : imageProj (imageMap x) = πE x :=
    congrArg (fun f : (expanded F s).prestable.curve ⟶ S => f x)
      (actualForgetOnlyMarkCanonicalAffineGluedComparison_over ground (expanded F s) h)
  have point (x : (expanded F s).prestable.curve) (hx : originalMap x ∈ Set.range s) :
      originalMap x = s (πE x) := by
    obtain ⟨t, ht⟩ := hx
    have hv : p F (s t) = t := congrArg (fun f : S ⟶ S => f t) hs
    rw [← ho, ← ht, hv]
  rw [actualUniversalExpansionComparison_iff ground F s hs h]
  constructor
  · intro H
    refine ⟨fun x y hx e =>
      actualUniversalExpansionToOriginal_off_section F s hs x y ((H x y).mp e) hx, ?_⟩
    intro x hx
    apply (H _ _).mpr
    exact (point x hx).trans (congrArg (fun f : S ⟶ F.prestable.curve => f (πE x))
      (actualUniversalExpansionToOriginal_mark F s)).symm
  · rintro ⟨hi, hm⟩ x y
    constructor
    · intro he
      by_cases hx : originalMap x ∈ Set.range s
      · have hy : originalMap y ∈ Set.range s := by
          by_contra h'
          exact h' ((hi y x h' he.symm).symm ▸ hx)
        have e : πE x = πE y := (hc x).symm.trans ((congrArg imageProj he).trans (hc y))
        rw [point x hx, point y hy, e]
      · exact congrArg originalMap (hi x y hx he)
    · intro he
      by_cases hx : originalMap x ∈ Set.range s
      · have hy : originalMap y ∈ Set.range s := he ▸ hx
        have e : πE x = πE y := (ho x).symm.trans ((congrArg (p F) he).trans (ho y))
        rw [hm x hx, hm y hy, e]
      · exact congrArg imageMap (actualUniversalExpansionToOriginal_off_section F s hs x y he hx)

end WP.AlgebraicGeometry.MarkedCurves
