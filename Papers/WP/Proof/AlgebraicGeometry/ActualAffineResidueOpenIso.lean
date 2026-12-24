import Papers.WP.Proof.AlgebraicGeometry.ActualAffineResidueSpecLocalIso
import Mathlib.AlgebraicGeometry.Morphisms.IsIso

/-! The actual isomorphisms on nested affine localizations give the original scheme
morphism restricted to genuine target open neighbourhoods. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry

private abbrev specRH {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :=
  Spec.map (CommRingCat.ofHom f)

private abbrev awayι {A : Type} [CommRing A] (a : A) :=
  specRH (algebraMap A (Localization.Away a))

/-- The actual affine principal localization square is a genuine pullback of schemes. -/
theorem isPullback_actualSpecAwayMap {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (a : A) :
    IsPullback (specRH (Localization.awayMap f a)) (awayι (f a)) (awayι a) (specRH f) := by
  apply IsOpenImmersion.isPullback
  · simp only [specRH, awayι, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact (IsLocalization.map_comp _).symm
  · rw [show (awayι a).opensRange = PrimeSpectrum.basicOpen a from
        Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of A) a,
      show (awayι (f a)).opensRange = PrimeSpectrum.basicOpen (f a) from
        Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of B) (f a)]
    exact SpecMap_preimage_basicOpen (CommRingCat.ofHom f) a

/-- The exact nested affine residue isomorphism gives a neighbourhood on the real
target where the original affine comparison restricts to an isomorphism. -/
theorem actualAffineRelativeMap_exists_restrictIso_of_residueFibreIso
    {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
    [Module.FinitePresentation A B] [Module.Flat R B] (x : PrimeSpectrum A)
    (h : IsIso (actualAffineRelativeBaseChangeMap R A B
      (x.comap (algebraMap R A)).asIdeal.ResidueField)) :
    ∃ U : (Spec (CommRingCat.of A)).Opens, x ∈ U ∧
      IsIso (specRH (algebraMap A B) ∣_ U) := by
  obtain ⟨a, b, hx, hb⟩ := actualAffineRelativeMap_exists_nested_specIso_of_residueFibreIso x h
  let f := algebraMap A B
  let f' := Localization.awayMap f a
  let g := specRH (Localization.awayMap f' b)
  let i := awayι b ≫ awayι a
  let j := awayι (f' b) ≫ awayι (f a)
  let U := i.opensRange
  let hp : IsPullback g j i (specRH f) :=
    (isPullback_actualSpecAwayMap f' b).paste_vert (isPullback_actualSpecAwayMap f a)
  let e : Arrow.mk g ≅ Arrow.mk (pullback.snd (specRH f) i) :=
    Arrow.isoMk hp.flip.isoPullback (Iso.refl _) (by simp)
  refine ⟨U, hx, ?_⟩
  exact (MorphismProperty.arrow_mk_iso_iff (.isomorphisms _)
    (morphismRestrictOpensRange (specRH f) i ≪≫ e.symm)).mpr hb

end WP.AlgebraicGeometry
