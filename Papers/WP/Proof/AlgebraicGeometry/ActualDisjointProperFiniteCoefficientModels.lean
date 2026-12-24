import Papers.WP.Proof.AlgebraicGeometry.ActualProperFiniteCoefficientModels
import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedModelScalarRefinement

/-! The original disjoint ordered markings can also be made disjoint on
the actual proper finite-coefficient model. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace WP.AlgebraicGeometry.MarkedCurves

open ActualFiniteCoefficientStage

private theorem ranges_disjoint_of_sections_not_equal {S X : Scheme.{0}}
    (p : X ⟶ S) (a b : S ⟶ X) (ha : a ≫ p = 𝟙 S) (hb : b ≫ p = 𝟙 S)
    (h : ∀ x : S, a x ≠ b x) : Disjoint (Set.range a) (Set.range b) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  have H := congrArg (fun z ↦ p z) hy
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ha, hb] at H
  exact h x ((show y = x from H) ▸ hy).symm

variable (K R : Type) [Field K] [CommRing R] [Algebra K R]

private abbrev coefficientSchemes := (affineFiniteCoefficientRingDiagram K R).op ⋙ Scheme.Spec

private theorem exists_actualDisjointFiniteCoefficientRefinement
    (Q : MorphismProperty Scheme.{0}) [MorphismProperty.IsStableUnderBaseChange Q]
    {J : Type} [Finite J] {X Y : Scheme.{0}} (w : Finset R) (p : Y ⟶ stageSpec K R w)
    [IsProper p] (hQ : Q p) (g : X ⟶ Spec (CommRingCat.of R))
    (E : X ≅ pullback (baseMap K R w) p) (hE : E.hom ≫ pullback.fst _ _ = g)
    (a : J → (Spec (CommRingCat.of R) ⟶ X)) (ha : ∀ j, a j ≫ g = 𝟙 _)
    (b : J → (stageSpec K R w ⟶ Y)) (hb : ∀ j, b j ≫ p = 𝟙 _)
    (hRead : ∀ j, a j ≫ E.hom ≫ pullback.snd _ _ = baseMap K R w ≫ b j)
    (hD : Pairwise fun j l ↦ Disjoint (Set.range (a j)) (Set.range (a l))) :
    ∃ (z : Finset R) (Z : Scheme.{0}) (pZ : Z ⟶ stageSpec K R z)
      (E' : X ≅ pullback (baseMap K R z) pZ) (b' : J → (stageSpec K R z ⟶ Z)),
      Q pZ ∧ IsProper pZ ∧ E'.hom ≫ pullback.fst _ _ = g ∧
      (∀ j, b' j ≫ pZ = 𝟙 _) ∧
      (∀ j, a j ≫ E'.hom ≫ pullback.snd _ _ = baseMap K R z ≫ b' j) ∧
      Pairwise fun j l ↦ Disjoint (Set.range (b' j)) (Set.range (b' l)) := by
  let D := coefficientSchemes K R
  let c := affineFiniteCoefficientSchemeCone K R
  have hc : IsLimit c := affineFiniteCoefficientSchemeCone_isLimit K R
  have _ {i j : (Finset R)ᵒᵖ} (u : i ⟶ j) : IsAffineHom (D.map u) := by
    change IsAffineHom (Spec.map ((affineFiniteCoefficientRingDiagram K R).map u.unop))
    infer_instance
  have _ (i : (Finset R)ᵒᵖ) : CompactSpace ↥(D.obj i) := by
    change CompactSpace ↥(stageSpec K R i.unop)
    infer_instance
  have hDistinct : Pairwise fun j l ↦ ∀ x : c.pt,
      actualScalarSection (c.π.app (op w)) p (b j) (hb j) x ≠
        actualScalarSection (c.π.app (op w)) p (b l) (hb l) x := by
    intro j l hjl x hx
    have hComp (i : J) : E.hom (a i x) =
        actualScalarSection (c.π.app (op w)) p (b i) (hb i) x :=
      congrArg (fun f : c.pt ⟶ pullback (baseMap K R w) p ↦ f x)
        (actualMarkedComparison_eq_scalarSection (baseMap K R w) p g E hE
          (a i) (ha i) (b i) (hb i) (hRead i))
    have hy : a j x = a l x :=
      E.hom.homeomorph.injective ((hComp j).trans (hx.trans (hComp l).symm))
    exact Set.disjoint_left.mp (hD hjl) ⟨x, rfl⟩ ⟨x, hy.symm⟩
  obtain ⟨k, u, hu⟩ := exists_actualFiniteStage_disjointSections D c hc p b hb hDistinct
  let v := D.map u
  let b' (j : J) := actualScalarSection v p (b j) (hb j)
  have hq : baseMap K R k.unop ≫ v = baseMap K R w := c.w u
  obtain ⟨E', hE', hRead'⟩ := exists_actualMarkedModel_scalarRefinement
    (baseMap K R k.unop) v (baseMap K R w) hq p g E hE a ha b hb hRead
  have hb' (j : J) : b' j ≫ pullback.fst v p = 𝟙 _ := actualScalarSection_fst v p (b j) (hb j)
  refine ⟨k.unop, _, pullback.fst v p, E', b', MorphismProperty.pullback_fst _ _ hQ,
    inferInstance, hE', hb', hRead', ?_⟩
  exact fun j l hjl ↦ ranges_disjoint_of_sections_not_equal _ _ _ (hb' j) (hb' l) (hu hjl)

/-- Over every complex affine base, the original stable trinion has an
actual smooth proper finite-coefficient model with disjoint marks. -/
theorem exists_actualStableTrinionDisjointSmoothProperFiniteCoefficientModel
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) 0 3) [Algebra ℂ R] :
    ∃ (w : Finset R) (Z : Scheme.{0}) (pZ : Z ⟶ stageSpec ℂ R w)
      (E : F.prestable.curve ≅ pullback (baseMap ℂ R w) pZ)
      (τ : Fin 3 → (stageSpec ℂ R w ⟶ Z)),
      Smooth pZ ∧ IsProper pZ ∧ E.hom ≫ pullback.fst _ _ = F.prestable.projection ∧
      (∀ j, τ j ≫ pZ = 𝟙 _) ∧
      (∀ j, F.prestable.marks j ≫ E.hom ≫ pullback.snd _ _ = baseMap ℂ R w ≫ τ j) ∧
      Pairwise fun j l ↦ Disjoint (Set.range (τ j)) (Set.range (τ l)) := by
  obtain ⟨w, Y, p, E, b, hSm, hP, hE, hb, hRead⟩ :=
    exists_actualStableTrinionSmoothProperFiniteCoefficientMarkedModel R F
  have _ : Smooth p := hSm
  have _ : IsProper p := hP
  exact exists_actualDisjointFiniteCoefficientRefinement ℂ R @Smooth w p hSm
    F.prestable.projection E hE
    F.prestable.marks F.prestable.section_eq b hb hRead F.prestable.disjoint

/-- The original nodal stable marked family admits a proper finitely
presented finite-coefficient model with all marks disjoint. Their pullbacks
are the original ordered sections on the whole original curve. -/
theorem exists_actualStableMarkedCurveDisjointProperFiniteCoefficientModel
    {g n : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n) [Algebra ℂ R] :
    ∃ (w : Finset R) (Z : Scheme.{0}) (pZ : Z ⟶ stageSpec ℂ R w)
      (E : F.prestable.curve ≅ pullback (baseMap ℂ R w) pZ)
      (τ : Fin n → (stageSpec ℂ R w ⟶ Z)),
      LocallyOfFinitePresentation pZ ∧ IsProper pZ ∧
      E.hom ≫ pullback.fst _ _ = F.prestable.projection ∧
      (∀ j, τ j ≫ pZ = 𝟙 _) ∧
      (∀ j, F.prestable.marks j ≫ E.hom ≫ pullback.snd _ _ = baseMap ℂ R w ≫ τ j) ∧
      Pairwise fun j l ↦ Disjoint (Set.range (τ j)) (Set.range (τ l)) := by
  obtain ⟨w, Y, p, E, b, hFP, hP, hE, hb, hRead⟩ :=
    exists_actualStableMarkedCurveProperFiniteCoefficientModel R g n F
  have _ : IsProper p := hP
  exact exists_actualDisjointFiniteCoefficientRefinement ℂ R @LocallyOfFinitePresentation w p hFP
    F.prestable.projection E hE F.prestable.marks F.prestable.section_eq b hb hRead
    F.prestable.disjoint

end WP.AlgebraicGeometry.MarkedCurves
