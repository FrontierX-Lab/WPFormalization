import Papers.WP.Proof.AlgebraicGeometry.ActualProperFiniteCoefficientRefinement
import Papers.WP.Proof.AlgebraicGeometry.ActualNoetherianOpenScalarModel
import Papers.WP.Proof.AlgebraicGeometry.ActualSmoothFiniteCoefficientSchemeModel

/-! Smooth proper morphisms over the original affine base descend to a
finite coefficient model whose scalar extension is the original scheme. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

open ActualFiniteCoefficientStage

/-- The literal proper scalar extension comes from a Noetherian open
which retains the given source-local property. -/
theorem exists_actualNoetherianProperScalarModel_with_property {S T X Y : Scheme.{0}}
    (Q : MorphismProperty Scheme.{0}) [IsZariskiLocalAtSource Q]
    [IsLocallyNoetherian S] [CompactSpace T] (s : T ⟶ S)
    (g : X ⟶ T) [IsProper g] (p : Y ⟶ S) [LocallyOfFinitePresentation p] (hQ : Q p)
    (E : X ≅ pullback s p) (hE : E.hom ≫ pullback.fst s p = g) :
    ∃ (Y₀ : Scheme.{0}) (p₀ : Y₀ ⟶ S) (A : X ≅ pullback s p₀),
      IsNoetherian Y₀ ∧ LocallyOfFinitePresentation p₀ ∧ Q p₀ ∧ IsProper (pullback.fst s p₀) ∧
        A.hom ≫ pullback.fst s p₀ = g := by
  have _ : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace g
  have _ : CompactSpace ↥(pullback s p) := E.hom.homeomorph.compactSpace
  obtain ⟨U, E₀, hUnoeth, hE₀⟩ := exists_actualNoetherianOpenScalarModel s p
  have _ : IsNoetherian U.toScheme := hUnoeth
  let p₀ := U.ι ≫ p
  let A := E ≪≫ E₀
  have hA : A.hom ≫ pullback.fst s p₀ = g := by
    change E.hom ≫ E₀.hom ≫ pullback.fst s p₀ = g
    rw [hE₀, hE]
  have hQ₀ : Q p₀ := IsZariskiLocalAtSource.comp hQ U.ι
  have _ : LocallyOfFinitePresentation p₀ := inferInstanceAs (LocallyOfFinitePresentation (U.ι ≫ p))
  have _ : IsProper (pullback.fst s p₀) := by
    apply (MorphismProperty.cancel_left_of_respectsIso @IsProper A.hom _).mp
    rw [hA]
    infer_instance
  exact ⟨U.toScheme, p₀, A, hUnoeth, inferInstance, hQ₀, inferInstance, hA⟩

/-- A literal compact scalar extension of a smooth model is also the
scalar extension of a Noetherian open smooth model. -/
theorem exists_actualNoetherianSmoothProperScalarModel {S T X Y : Scheme.{0}}
    [IsLocallyNoetherian S] [CompactSpace T] (s : T ⟶ S)
    (g : X ⟶ T) [IsProper g] (p : Y ⟶ S) [Smooth p]
    (E : X ≅ pullback s p) (hE : E.hom ≫ pullback.fst s p = g) :
    ∃ (Y₀ : Scheme.{0}) (p₀ : Y₀ ⟶ S) (A : X ≅ pullback s p₀),
      IsNoetherian Y₀ ∧ Smooth p₀ ∧ IsProper (pullback.fst s p₀) ∧
        A.hom ≫ pullback.fst s p₀ = g := by
  obtain ⟨Y₀, p₀, A, hN, _, hSmooth, hProper, hA⟩ :=
    exists_actualNoetherianProperScalarModel_with_property @Smooth s g p inferInstance E hE
  exact ⟨Y₀, p₀, A, hN, hSmooth, hProper, hA⟩

variable (K R : Type) [Field K] [CommRing R] [Algebra K R]

private theorem exists_actualProperFiniteCoefficientSchemeModel_with_property
    (Q : MorphismProperty Scheme.{0}) [IsZariskiLocalAtSource Q]
    [MorphismProperty.IsStableUnderBaseChange Q]
    {X Y : Scheme.{0}} (g : X ⟶ Spec (CommRingCat.of R)) [IsProper g]
    (s : Finset R) (p : Y ⟶ stageSpec K R s) [LocallyOfFinitePresentation p] (hQ : Q p)
    (E : X ≅ pullback (baseMap K R s) p) (hE : E.hom ≫ pullback.fst _ _ = g) :
    ∃ (w : Finset R) (Z : Scheme.{0}) (pZ : Z ⟶ stageSpec K R w)
      (E' : X ≅ pullback (baseMap K R w) pZ),
      Q pZ ∧ IsProper pZ ∧ E'.hom ≫ pullback.fst _ _ = g := by
  have _ : IsLocallyNoetherian (stageSpec K R s) :=
    (stageSpec_isNoetherian K R s).toIsLocallyNoetherian
  obtain ⟨Y₀, p₀, A, hN, hFP, hProperty, hPr, hA⟩ :=
    exists_actualNoetherianProperScalarModel_with_property Q (baseMap K R s) g p hQ E hE
  have _ : IsNoetherian Y₀ := hN
  have _ : LocallyOfFinitePresentation p₀ := hFP
  have _ : IsProper (pullback.fst (baseMap K R s) p₀) := hPr
  obtain ⟨w, Z, pZ, B, hSmooth, hProper, hB⟩ :=
    exists_actualProperFiniteCoefficientRefinement_with_property K R Q s p₀ hProperty
  exact ⟨w, Z, pZ, A ≪≫ B, hSmooth, hProper,
    (Category.assoc _ _ _).trans ((congrArg (fun f ↦ A.hom ≫ f) hB).trans hA)⟩

/-- The actual smooth proper scheme has a smooth proper model over its
finite coefficient diagram. -/
theorem exists_actualSmoothProperFiniteCoefficientSchemeModel {X : Scheme.{0}}
    (g : X ⟶ Spec (CommRingCat.of R)) [Smooth g] [IsProper g] :
    ∃ (w : Finset R) (Z : Scheme.{0}) (pZ : Z ⟶ stageSpec K R w)
      (E : X ≅ pullback (baseMap K R w) pZ),
      Smooth pZ ∧ IsProper pZ ∧ E.hom ≫ pullback.fst _ _ = g := by
  obtain ⟨s, Y, p, E, hp, hE⟩ := exists_actualSmoothFiniteCoefficientSchemeModel K R g
  have _ : Smooth p := hp
  exact exists_actualProperFiniteCoefficientSchemeModel_with_property K R @Smooth g s p hp E hE

/-- The original proper finitely presented scheme over the affine base is
literally the scalar extension of a proper finite-coefficient model. -/
theorem exists_actualProperFinitePresentationCoefficientSchemeModel {X : Scheme.{0}}
    (g : X ⟶ Spec (CommRingCat.of R)) [LocallyOfFinitePresentation g] [IsProper g] :
    ∃ (w : Finset R) (Z : Scheme.{0}) (pZ : Z ⟶ stageSpec K R w)
      (E : X ≅ pullback (baseMap K R w) pZ),
      LocallyOfFinitePresentation pZ ∧ IsProper pZ ∧ E.hom ≫ pullback.fst _ _ = g := by
  obtain ⟨s, Y, p, E, hp, hE⟩ := exists_actualFinitelyPresentedFiniteCoefficientSchemeModel K R g
  have _ : LocallyOfFinitePresentation p := hp
  exact exists_actualProperFiniteCoefficientSchemeModel_with_property K R
    @LocallyOfFinitePresentation g s p hp E hE

end WP.AlgebraicGeometry.MarkedCurves
