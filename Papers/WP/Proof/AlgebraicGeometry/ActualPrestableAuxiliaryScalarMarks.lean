import Papers.WP.Proof.AlgebraicGeometry.ActualSmoothMarkedProperFiniteCoefficientModel

/-! Spread disjoint smooth sections before imposing stability. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.PrestableLog.Auxiliary

open Opposite ActualFiniteCoefficientStage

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

theorem exists_actualPrestableMarkedCurveDisjointProperFiniteCoefficientModel
    {g n : ℕ} (F : PointedPrestableFamily (Spec (CommRingCat.of R)) g n) [Algebra ℂ R] :
    ∃ (w : Finset R) (Z : Scheme.{0}) (pZ : Z ⟶ stageSpec ℂ R w)
      (E : F.curve ≅ pullback (baseMap ℂ R w) pZ)
      (τ : Fin n → (stageSpec ℂ R w ⟶ Z)),
      LocallyOfFinitePresentation pZ ∧ IsProper pZ ∧
      E.hom ≫ pullback.fst _ _ = F.projection ∧
      (∀ j, τ j ≫ pZ = 𝟙 _) ∧
      (∀ j, F.marks j ≫ E.hom ≫ pullback.snd _ _ = baseMap ℂ R w ≫ τ j) ∧
      Pairwise fun j l ↦ Disjoint (Set.range (τ j)) (Set.range (τ l)) := by
  let _ := F.proper
  let _ := F.lfp
  obtain ⟨w, Y, p, E, b, hFP, hP, hE, hb, hRead⟩ :=
    exists_actualProperFinitePresentationMarkedCoefficientModel ℂ R F.projection
      F.marks F.section_eq
  have _ : IsProper p := hP
  exact exists_actualDisjointFiniteCoefficientRefinement ℂ R @LocallyOfFinitePresentation w p hFP
    F.projection E hE F.marks F.section_eq b hb hRead
    F.disjoint

private theorem sectionRange_disjoint_after_scalar {S T X : Scheme.{0}} (v : T ⟶ S)
    (p : X ⟶ S) (a b : S ⟶ X) (ha : a ≫ p = 𝟙 _) (hb : b ≫ p = 𝟙 _)
    (h : Disjoint (Set.range a) (Set.range b)) :
    Disjoint (Set.range (actualScalarSection v p a ha))
      (Set.range (actualScalarSection v p b hb)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  have hxy := congrArg (fun z ↦ pullback.fst v p z) hy
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, actualScalarSection_fst,
    actualScalarSection_fst] at hxy
  have hPoint := (actualScalarSection_apply_eq_iff v p a b ha hb x).mp
    ((show y = x from hxy) ▸ hy).symm
  exact Set.disjoint_left.mp h ⟨v x, rfl⟩ ⟨v x, hPoint.symm⟩

set_option maxHeartbeats 1500000 in
-- The proof checks the literal base and section maps of both pullback presentations.
theorem exists_actualPrestableMarkedCurveSmoothMarksProperFiniteCoefficientModel
    (R : Type) [CommRing R] [Algebra ℂ R]
    {g n : ℕ} (F : PointedPrestableFamily (Spec (CommRingCat.of R)) g n) :
    ∃ (w : Finset R) (Z : Scheme.{0}) (pZ : Z ⟶ stageSpec ℂ R w)
      (E : F.curve ≅ pullback (baseMap ℂ R w) pZ)
      (τ : Fin n → (stageSpec ℂ R w ⟶ Z)),
      LocallyOfFinitePresentation pZ ∧ IsProper pZ ∧
      E.hom ≫ pullback.fst _ _ = F.projection ∧
      (∀ j, τ j ≫ pZ = 𝟙 _) ∧
      (∀ j, F.marks j ≫ E.hom ≫ pullback.snd _ _ = baseMap ℂ R w ≫ τ j) ∧
      (Pairwise fun j l ↦ Disjoint (Set.range (τ j)) (Set.range (τ l))) ∧
      (∀ j, Nonempty (SmoothSectionNeighbourhood pZ (τ j))) := by
  obtain ⟨w, Y, p, E, b, hFP, hP, hE, hb, hRead, hD⟩ :=
    exists_actualPrestableMarkedCurveDisjointProperFiniteCoefficientModel R F
  let q := baseMap ℂ R w
  let r := pullback.fst q p
  let _ : LocallyOfFinitePresentation p := hFP
  let _ : IsProper p := hP
  let _ : LocallyOfFinitePresentation r := MorphismProperty.pullback_fst _ _ hFP
  have hOriginal (j : Fin n) (x : Spec (CommRingCat.of R)) :
      actualScalarSection q p (b j) (hb j) x ∈ r.smoothLocus := by
    let N := F.smoothMarks j
    let _ : IsOpenImmersion N.j := N.open_j
    let _ : IsOpenImmersion (N.j ≫ E.hom) := inferInstance
    have hSmooth : Smooth ((N.j ≫ E.hom) ≫ r) := by
      rw [Category.assoc, hE]
      exact N.smooth
    let _ : Smooth ((N.j ≫ E.hom) ≫ r) := hSmooth
    have H : (N.j ≫ E.hom) (N.sectionLift x) ∈ r.smoothLocus := by
      change N.sectionLift x ∈ (N.j ≫ E.hom) ⁻¹ᵁ r.smoothLocus
      rw [Scheme.Hom.preimage_smoothLocus_eq, Scheme.Hom.smoothLocus_eq_top]
      exact Set.mem_univ _
    rw [← Scheme.Hom.comp_apply, ← Category.assoc, N.factor,
      actualMarkedComparison_eq_scalarSection q p _ E hE (F.marks j)
        (F.section_eq j) (b j) (hb j) (hRead j)] at H
    exact H
  obtain ⟨i, hi⟩ := exists_actualFiniteCoefficientSmoothSections ℂ R p b hb hOriginal
  let v := (toStage ℂ R w).app i
  let u := baseMap ℂ R i.left.unop
  let p' := pullback.fst v p
  let b' (j : Fin n) := actualScalarSection v p (b j) (hb j)
  let _ : LocallyOfFinitePresentation p' := MorphismProperty.pullback_fst _ _ hFP
  let _ : IsProper p' := MorphismProperty.pullback_fst _ _ hP
  obtain ⟨E', hE', hRead'⟩ := exists_actualMarkedModel_scalarRefinement u v q
    (stageCone_base ℂ R w i) p _ E hE F.marks F.section_eq b hb hRead
  refine ⟨i.left.unop, _, p', E', b', inferInstance, inferInstance, hE',
    fun j ↦ actualScalarSection_fst v p (b j) (hb j), hRead', ?_, fun j ↦ ?_⟩
  · exact fun j l hjl ↦ sectionRange_disjoint_after_scalar v p (b j) (b l) (hb j) (hb l) (hD hjl)
  · let V := p'.smoothLocus
    have hRange : Set.range (b' j) ⊆ Set.range V.ι := by
      rintro _ ⟨x, rfl⟩
      exact ⟨⟨b' j x, hi j x⟩, rfl⟩
    exact ⟨{
      U := V
      j := V.ι
      sectionLift := IsOpenImmersion.lift V.ι (b' j) hRange
      factor := IsOpenImmersion.lift_fac _ _ _
      smooth := smoothLocus_openRestriction_smooth p' }⟩

end WP.AlgebraicGeometry.MarkedCurves.PrestableLog.Auxiliary
