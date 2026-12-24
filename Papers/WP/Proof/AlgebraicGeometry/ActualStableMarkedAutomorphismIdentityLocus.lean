import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedDiagonalLocalRepresentatives
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified

/-! The identity locus of an original marked automorphism is a clopen subscheme. -/

noncomputable section
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace WP.AlgebraicGeometry.MarkedCurves

private theorem isOpenImmersion_markedEqualizer {S : Scheme.{0}} {X Y : Over S}
    [FormallyUnramified Y.hom] [LocallyOfFiniteType Y.hom] (a b : X ⟶ Y) :
    IsOpenImmersion (equalizer.ι a b).left := by
  refine MorphismProperty.of_isPullback
    ((Limits.isPullback_equalizer_prod a b).map (Over.forget _)).flip ?_
  rw [← MorphismProperty.cancel_right_of_respectsIso @IsOpenImmersion _
    (Over.prodLeftIsoPullback Y Y).hom]
  convert! (inferInstance : IsOpenImmersion (pullback.diagonal Y.hom))
  ext1 <;> simp [← Over.comp_left]

variable {S : Scheme.{0}} {g n : ℕ} (F : StableMarkedCurveFamily S g n)

private abbrev H := (actualStableMarkedIsomorphismZariskiSheaf F F).obj

/-- The equality locus of two genuine marked automorphisms is represented by
an open and closed immersion on the original test scheme. Its functor of
points tests equality of the actual marked arrows on every base change. -/
theorem exists_actualStableMarkedAutomorphism_clopenEqualityLocus
    (Y : Over S) [IsSeparated Y.hom] [FormallyUnramified Y.hom] [LocallyOfFiniteType Y.hom]
    (E : (H F).RepresentableBy Y) (T : Over S) (a b : (H F).obj (op T)) :
    ∃ (W : Over S) (j : W ⟶ T), IsOpenImmersion j.left ∧ IsClosedImmersion j.left ∧
      ∀ (U : Over S) (u : U ⟶ T),
        (H F).map u.op a = (H F).map u.op b ↔ ∃ v : U ⟶ W, v ≫ j = u := by
  let f : T ⟶ Y := E.homEquiv.symm a
  let k : T ⟶ Y := E.homEquiv.symm b
  let j := equalizer.ι f k
  refine ⟨equalizer f k, j, isOpenImmersion_markedEqualizer f k, inferInstance, ?_⟩
  intro U u
  have hEq : (H F).map u.op a = (H F).map u.op b ↔ u ≫ f = u ≫ k := by
    constructor
    · intro h
      apply E.homEquiv.injective
      simpa only [E.homEquiv_comp, f, k, Equiv.apply_symm_apply] using h
    · intro h
      simpa only [E.homEquiv_comp, f, k, Equiv.apply_symm_apply] using congrArg E.homEquiv h
  rw [hEq]
  constructor
  · intro h
    exact ⟨equalizer.lift u h, equalizer.lift_ι u h⟩
  · rintro ⟨v, rfl⟩
    exact (Category.assoc v j f).trans
      ((congrArg (fun t ↦ v ≫ t) (equalizer.condition f k)).trans (Category.assoc v j k).symm)

/-- The actual relative coordinates construct the clopen identity locus,
without making a choice of affine chart on the test scheme. -/
theorem exists_actualStableMarkedAutomorphism_clopenIdentityLocus_of_affineCoordinates
    (p : S ⟶ Spec (CommRingCat.of ℂ)) (A : S.AffineOpenCover.{0})
    (D : ∀ i, ActualStableMarkedDiagonalCoordinates
      (cartesianStableFamily F (A.f i)) (cartesianStableFamily F (A.f i)))
    (T : Over S) (a : cartesianStableFamily F T.hom ⟶ cartesianStableFamily F T.hom) :
    ∃ (W : Over S) (j : W ⟶ T), IsOpenImmersion j.left ∧ IsClosedImmersion j.left ∧
      ∀ (U : Over S) (u : U ⟶ T),
        (H F).map u.op a = (H F).map u.op (𝟙 (cartesianStableFamily F T.hom)) ↔
          ∃ v : U ⟶ W, v ≫ j = u := by
  obtain ⟨Y, ⟨E⟩, hAff, hType, hUnram, _⟩ :=
    exists_actualStableMarkedIsomorphism_of_affineCoordinates F F p A D
  let : IsAffineHom Y.hom := hAff
  let : LocallyOfFiniteType Y.hom := hType
  let : FormallyUnramified Y.hom := hUnram
  exact exists_actualStableMarkedAutomorphism_clopenEqualityLocus F Y E T a (𝟙 _)

end WP.AlgebraicGeometry.MarkedCurves
