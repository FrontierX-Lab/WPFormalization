import Papers.WP.Proof.AlgebraicGeometry.ActualDisjointProperFiniteCoefficientModels
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteStageSmoothRelativeDimension

/-! The original stable trinion has an actual smooth proper curve model
with the same exact relative dimension and disjoint ordered sections. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace WP.AlgebraicGeometry.MarkedCurves

open ActualFiniteCoefficientStage

private theorem actualScalarSections_ranges_disjoint {S T X : Scheme.{0}}
    (s : T ⟶ S) (p : X ⟶ S) (a b : S ⟶ X) (ha : a ≫ p = 𝟙 S) (hb : b ≫ p = 𝟙 S)
    (hD : Disjoint (Set.range a) (Set.range b)) :
    Disjoint (Set.range (actualScalarSection s p a ha))
      (Set.range (actualScalarSection s p b hb)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  have H := congrArg (fun z ↦ pullback.snd s p z) hy
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply,
    actualScalarSection_snd, actualScalarSection_snd,
    Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at H
  exact Set.disjoint_left.mp hD ⟨s x, rfl⟩ ⟨s y, H⟩

variable (K R : Type) [Field K] [CommRing R] [Algebra K R]

private theorem exists_actualFixedDimensionDisjointProperRefinement {X Y : Scheme.{0}}
    {J : Type} (g : X ⟶ Spec (CommRingCat.of R)) (d : ℕ) [SmoothOfRelativeDimension d g]
    (w : Finset R) (p : Y ⟶ stageSpec K R w) [Smooth p] [IsProper p]
    (E : X ≅ pullback (baseMap K R w) p) (hE : E.hom ≫ pullback.fst _ _ = g)
    (a : J → (Spec (CommRingCat.of R) ⟶ X)) (ha : ∀ j, a j ≫ g = 𝟙 _)
    (b : J → (stageSpec K R w ⟶ Y)) (hb : ∀ j, b j ≫ p = 𝟙 _)
    (hRead : ∀ j, a j ≫ E.hom ≫ pullback.snd _ _ = baseMap K R w ≫ b j)
    (hD : Pairwise fun j l ↦ Disjoint (Set.range (b j)) (Set.range (b l))) :
    ∃ (z : Finset R) (Z : Scheme.{0}) (pZ : Z ⟶ stageSpec K R z)
      (E' : X ≅ pullback (baseMap K R z) pZ) (b' : J → (stageSpec K R z ⟶ Z)),
      SmoothOfRelativeDimension d pZ ∧ IsProper pZ ∧ E'.hom ≫ pullback.fst _ _ = g ∧
      (∀ j, b' j ≫ pZ = 𝟙 _) ∧
      (∀ j, a j ≫ E'.hom ≫ pullback.snd _ _ = baseMap K R z ≫ b' j) ∧
      Pairwise fun j l ↦ Disjoint (Set.range (b' j)) (Set.range (b' l)) := by
  let D := stages K R w
  let t := toStage K R w
  let c := stageCone K R w
  let hc := stageCone_isLimit K R w
  have _ (i : Over (op w)) : CompactSpace ↥(pullback (t.app i) p) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.fst (t.app i) p)
  have hSource : SmoothOfRelativeDimension d (pullback.fst (baseMap K R w) p) := by
    apply (MorphismProperty.cancel_left_of_respectsIso (@SmoothOfRelativeDimension d) E.hom _).mp
    rw [hE]
    infer_instance
  obtain ⟨i, hi⟩ := exists_actualFiniteStageSmoothRelativeDimension p d D t c
    (baseMap K R w) (stageCone_base K R w) hc hSource
  let v := t.app i
  let Z := pullback v p
  let b' (j : J) := actualScalarSection v p (b j) (hb j)
  obtain ⟨E', hE', hRead'⟩ := exists_actualMarkedModel_scalarRefinement
    (baseMap K R i.left.unop) v (baseMap K R w) (stageCone_base K R w i)
    p g E hE a ha b hb hRead
  refine ⟨i.left.unop, Z, pullback.fst v p, E', b', hi, inferInstance, hE',
    fun j ↦ actualScalarSection_fst v p (b j) (hb j), hRead', ?_⟩
  exact fun j l hjl ↦ actualScalarSections_ranges_disjoint v p (b j) (b l) (hb j) (hb l) (hD hjl)

/-- The whole original stable trinion descends to an actual proper
relative curve with the three ordered disjoint sections. -/
theorem exists_actualStableTrinionSmoothRelativeCurveFiniteCoefficientModel
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) 0 3) [Algebra ℂ R] :
    ∃ (w : Finset R) (Z : Scheme.{0}) (pZ : Z ⟶ stageSpec ℂ R w)
      (E : F.prestable.curve ≅ pullback (baseMap ℂ R w) pZ)
      (τ : Fin 3 → (stageSpec ℂ R w ⟶ Z)),
      SmoothOfRelativeDimension 1 pZ ∧ IsProper pZ ∧
      E.hom ≫ pullback.fst _ _ = F.prestable.projection ∧
      (∀ j, τ j ≫ pZ = 𝟙 _) ∧
      (∀ j, F.prestable.marks j ≫ E.hom ≫ pullback.snd _ _ = baseMap ℂ R w ≫ τ j) ∧
      Pairwise fun j l ↦ Disjoint (Set.range (τ j)) (Set.range (τ l)) := by
  obtain ⟨w, Y, p, E, b, hSmooth, hProper, hE, hb, hRead, hD⟩ :=
    exists_actualStableTrinionDisjointSmoothProperFiniteCoefficientModel R F
  have _ : Smooth p := hSmooth
  have _ : IsProper p := hProper
  have _ : SmoothOfRelativeDimension 1 F.prestable.projection :=
    actualStableTrinionFamily_smoothOfRelativeDimensionOne
      (Spec.map (CommRingCat.ofHom (algebraMap ℂ R))) F
  exact exists_actualFixedDimensionDisjointProperRefinement ℂ R F.prestable.projection 1
    w p E hE F.prestable.marks F.prestable.section_eq b hb hRead hD

end WP.AlgebraicGeometry.MarkedCurves
