import Papers.WP.Proof.AlgebraicGeometry.ActualSmoothProperFiniteCoefficientSchemeModel
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteLimitSections

/-! An actual smooth proper finite-coefficient model of a marked scheme
can retain the original ordered marks. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace WP.AlgebraicGeometry.MarkedCurves

open ActualFiniteCoefficientStage

variable (K R : Type) [Field K] [CommRing R] [Algebra K R]

private theorem exists_actualProperMarkedFiniteCoefficientRefinement_with_property
    {X Z : Scheme.{0}} (Q : MorphismProperty Scheme.{0})
    [MorphismProperty.IsStableUnderBaseChange Q]
    (g : X ⟶ Spec (CommRingCat.of R))
    (w : Finset R) (pZ : Z ⟶ stageSpec K R w) [LocallyOfFinitePresentation pZ] [IsProper pZ]
    (hQ : Q pZ) (E' : X ≅ pullback (baseMap K R w) pZ)
    (hE' : E'.hom ≫ pullback.fst _ _ = g)
    {J : Type} [Finite J] (σ : J → (Spec (CommRingCat.of R) ⟶ X))
    (hσ : ∀ j, σ j ≫ g = 𝟙 _) :
    ∃ (w : Finset R) (Z : Scheme.{0}) (pZ : Z ⟶ stageSpec K R w)
      (E : X ≅ pullback (baseMap K R w) pZ)
      (τ : J → (stageSpec K R w ⟶ Z)),
      Q pZ ∧ IsProper pZ ∧ E.hom ≫ pullback.fst _ _ = g ∧
      (∀ j, τ j ≫ pZ = 𝟙 _) ∧
      ∀ j, σ j ≫ E.hom ≫ pullback.snd _ _ = baseMap K R w ≫ τ j := by
  obtain ⟨j, τ, E'', hBase, hτ, hRead⟩ := exists_actualMarkedSchemeModel_at_finiteStage
    (stages K R w) (toStage K R w) (stageCone K R w) (baseMap K R w)
    (stageCone_base K R w) pZ (stageCone_isLimit K R w) g E' hE' σ hσ
  exact ⟨j.left.unop, _, pullback.fst ((toStage K R w).app j) pZ, E'', τ,
    MorphismProperty.pullback_fst _ _ hQ, inferInstance, hBase, hτ, hRead⟩

/-- The actual smooth proper scheme and any finite list of sections
have an actual smooth proper model over a finite coefficient ring. -/
theorem exists_actualSmoothProperMarkedFiniteCoefficientModel {X : Scheme.{0}}
    (g : X ⟶ Spec (CommRingCat.of R)) [Smooth g] [IsProper g]
    {J : Type} [Finite J] (σ : J → (Spec (CommRingCat.of R) ⟶ X))
    (hσ : ∀ j, σ j ≫ g = 𝟙 _) :
    ∃ (w : Finset R) (Z : Scheme.{0}) (pZ : Z ⟶ stageSpec K R w)
      (E : X ≅ pullback (baseMap K R w) pZ)
      (τ : J → (stageSpec K R w ⟶ Z)),
      Smooth pZ ∧ IsProper pZ ∧ E.hom ≫ pullback.fst _ _ = g ∧
      (∀ j, τ j ≫ pZ = 𝟙 _) ∧
      ∀ j, σ j ≫ E.hom ≫ pullback.snd _ _ = baseMap K R w ≫ τ j := by
  obtain ⟨w, Z, pZ, E', hSmooth, hProper, hE'⟩ :=
    exists_actualSmoothProperFiniteCoefficientSchemeModel K R g
  have _ : Smooth pZ := hSmooth
  have _ : IsProper pZ := hProper
  exact exists_actualProperMarkedFiniteCoefficientRefinement_with_property K R @Smooth
    g w pZ hSmooth E' hE' σ hσ

/-- The actual proper finitely presented scheme and any finite list of sections
have an actual proper finitely presented model over a finite coefficient ring. -/
theorem exists_actualProperFinitePresentationMarkedCoefficientModel {X : Scheme.{0}}
    (g : X ⟶ Spec (CommRingCat.of R)) [LocallyOfFinitePresentation g] [IsProper g]
    {J : Type} [Finite J] (σ : J → (Spec (CommRingCat.of R) ⟶ X))
    (hσ : ∀ j, σ j ≫ g = 𝟙 _) :
    ∃ (w : Finset R) (Z : Scheme.{0}) (pZ : Z ⟶ stageSpec K R w)
      (E : X ≅ pullback (baseMap K R w) pZ)
      (τ : J → (stageSpec K R w ⟶ Z)),
      LocallyOfFinitePresentation pZ ∧ IsProper pZ ∧ E.hom ≫ pullback.fst _ _ = g ∧
      (∀ j, τ j ≫ pZ = 𝟙 _) ∧
      ∀ j, σ j ≫ E.hom ≫ pullback.snd _ _ = baseMap K R w ≫ τ j := by
  obtain ⟨w, Z, pZ, E', hFP, hProper, hE'⟩ :=
    exists_actualProperFinitePresentationCoefficientSchemeModel K R g
  have _ : LocallyOfFinitePresentation pZ := hFP
  have _ : IsProper pZ := hProper
  exact exists_actualProperMarkedFiniteCoefficientRefinement_with_property K R
    @LocallyOfFinitePresentation g w pZ hFP E' hE' σ hσ

/-- The whole original stable trinion over an arbitrary complex affine
base has an actual smooth proper finite-coefficient model preserving its
three ordered original sections. -/
theorem exists_actualStableTrinionSmoothProperFiniteCoefficientMarkedModel
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) 0 3) [Algebra ℂ R] :
    ∃ (w : Finset R) (Z : Scheme.{0}) (pZ : Z ⟶ stageSpec ℂ R w)
      (E : F.prestable.curve ≅ pullback (baseMap ℂ R w) pZ)
      (τ : Fin 3 → (stageSpec ℂ R w ⟶ Z)),
      Smooth pZ ∧ IsProper pZ ∧ E.hom ≫ pullback.fst _ _ = F.prestable.projection ∧
      (∀ j, τ j ≫ pZ = 𝟙 _) ∧
      ∀ j, F.prestable.marks j ≫ E.hom ≫ pullback.snd _ _ = baseMap ℂ R w ≫ τ j := by
  have _ : Smooth F.prestable.projection :=
    actualStableTrinionFamily_smooth (Spec.map (CommRingCat.ofHom (algebraMap ℂ R))) F
  have _ : IsProper F.prestable.projection := F.prestable.proper
  exact exists_actualSmoothProperMarkedFiniteCoefficientModel ℂ R F.prestable.projection
    F.prestable.marks F.prestable.section_eq

/-- The original stable family, including a possibly nodal total scheme,
has a whole proper finite-presentation coefficient model with the actual
ordered marking comparison. -/
theorem exists_actualStableMarkedCurveProperFiniteCoefficientModel (g n : ℕ)
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n) [Algebra ℂ R] :
    ∃ (w : Finset R) (Z : Scheme.{0}) (pZ : Z ⟶ stageSpec ℂ R w)
      (E : F.prestable.curve ≅ pullback (baseMap ℂ R w) pZ)
      (τ : Fin n → (stageSpec ℂ R w ⟶ Z)),
      LocallyOfFinitePresentation pZ ∧ IsProper pZ ∧
      E.hom ≫ pullback.fst _ _ = F.prestable.projection ∧
      (∀ j, τ j ≫ pZ = 𝟙 _) ∧
      ∀ j, F.prestable.marks j ≫ E.hom ≫ pullback.snd _ _ = baseMap ℂ R w ≫ τ j := by
  have _ : LocallyOfFinitePresentation F.prestable.projection := F.prestable.lfp
  have _ : IsProper F.prestable.projection := F.prestable.proper
  exact exists_actualProperFinitePresentationMarkedCoefficientModel ℂ R F.prestable.projection
    F.prestable.marks F.prestable.section_eq

end WP.AlgebraicGeometry.MarkedCurves
