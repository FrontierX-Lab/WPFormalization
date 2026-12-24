import Papers.WP.Proof.AlgebraicGeometry.ActualAtlasCartesianReadout
import Papers.WP.Proof.AlgebraicGeometry.ActualAtlasOriginalOverlapTransition
import Papers.WP.Proof.AlgebraicGeometry.ActualOpenOverlapComparisonCartesian
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Noetherian

/-! The exact model of the actual pairwise intersections of scalar affine
charts, using the common finite-stage literal open comparisons. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

variable {I : Type} [Category.{0} I] [IsCofiltered I] {S X : Scheme.{0}}
  (D : I ⥤ Scheme.{0}) (t : D ⟶ (Functor.const I).obj S)
  (c : Cone D) (q : c.pt ⟶ S) (hq : ∀ i, c.π.app i ≫ t.app i = q)
  (g : X ⟶ c.pt) (U : X.OpenCover.{0}) {A : U.I₀ → Scheme.{0}} (p : ∀ j, A j ⟶ S)

private abbrev P {Y : Scheme.{0}} (h : Y ⟶ S) := actualBaseChangedAffineTransitionDiagram D t h
private abbrev C {Y : Scheme.{0}} (h : Y ⟶ S) :=
  actualBaseChangedAffineTransitionCone D t h c q hq

include hq

set_option maxHeartbeats 1800000 in
-- The proof checks dependent chart and overlap comparisons over the same stage.
/-- The original scheme's charts and actual pairwise overlaps have one
finite-stage model, with the original overlap projections preserved. -/
theorem exists_actualAtlasSpans_with_property_at_finiteStage
    (Q : MorphismProperty Scheme.{0}) [MorphismProperty.IsStableUnderBaseChange Q]
    [Finite U.I₀] [∀ {i j : I} (u : i ⟶ j), IsAffineHom (D.map u)]
    [∀ i : I, CompactSpace ↥(D.obj i)] [∀ i : I, QuasiSeparatedSpace (D.obj i)]
    [∀ j k, CompactSpace ↥(pullback (U.f j) (U.f k))]
    [∀ i j, NoetherianSpace ↥(pullback (t.app i) (p j))]
    [∀ j, LocallyOfFinitePresentation (p j)] [∀ j, IsAffineHom (p j)]
    (hQ : ∀ j, Q (p j))
    (hc : IsLimit c) (E : ∀ j, U.X j ≅ pullback q (p j))
    (hE : ∀ j, (E j).hom ≫ pullback.fst q (p j) = U.f j ≫ g) :
    ∃ (i : I) (M : ActualAtlasSpans (D.obj i) U.I₀),
      Nonempty (ActualAtlasCoverComparison g U (M.baseChange (c.π.app i))) ∧
      (∀ j, IsIso (M.inclusion j j)) ∧ (∀ j, M.transition j j = 𝟙 _) ∧
      (∀ j, Q (M.chartBase j)) ∧
      (∀ x, QuasiCompact (M.tripleBaseAt x)) ∧
      (∀ x, QuasiSeparated (M.tripleBaseAt x)) ∧
      (∀ x, LocallyOfFinitePresentation (M.tripleBaseAt x)) ∧
      (∀ j k, LocallyOfFiniteType (M.overlapBase j k)) := by
  classical
  obtain ⟨i, W, hTop, hW⟩ := exists_finiteActualAtlasOverlapOpens_at_stage U p D t c q hq hc E
  let V₀ (j k : U.I₀) := (C D t c q hq (p j)).π.app i ⁻¹ᵁ W j k
  have H₀ (j k : U.I₀) : V₀ j k = actualAtlasOverlapOpen U p q E j k := (hW j k).2
  let eOrig := actualAtlasOriginalOpenTransition U p q E V₀ H₀
  let J := U.I₀ × U.I₀
  let pA (x : J) := p x.1
  let pB (x : J) := p x.2
  let O (x : J) := W x.1 x.2
  let O' (x : J) := W x.2 x.1
  have _ (x : J) : QuasiCompact ((O x).ι ≫ pullback.fst (t.app i) (pA x)) := by
    have _ : CompactSpace ↥(W x.1 x.2).toScheme :=
      isCompact_iff_compactSpace.mp (hW x.1 x.2).1
    exact inferInstanceAs (QuasiCompact ((W x.1 x.2).ι ≫ pullback.fst (t.app i) (p x.1)))
  have _ (x : J) : QuasiCompact ((O' x).ι ≫ pullback.fst (t.app i) (pB x)) := by
    have _ : CompactSpace ↥(W x.2 x.1).toScheme :=
      isCompact_iff_compactSpace.mp (hW x.2 x.1).1
    exact inferInstanceAs (QuasiCompact ((W x.2 x.1).ι ≫ pullback.fst (t.app i) (p x.2)))
  have _ (x : J) : QuasiSeparated ((O x).ι ≫ pullback.fst (t.app i) (pA x)) := by
    exact inferInstanceAs (QuasiSeparated ((W x.1 x.2).ι ≫ pullback.fst (t.app i) (p x.1)))
  have _ (x : J) : QuasiSeparated ((O' x).ι ≫ pullback.fst (t.app i) (pB x)) := by
    exact inferInstanceAs (QuasiSeparated ((W x.2 x.1).ι ≫ pullback.fst (t.app i) (p x.2)))
  have _ (x : J) : LocallyOfFinitePresentation ((O x).ι ≫ pullback.fst (t.app i) (pA x)) := by
    exact inferInstanceAs
      (LocallyOfFinitePresentation ((W x.1 x.2).ι ≫ pullback.fst (t.app i) (p x.1)))
  have _ (x : J) : LocallyOfFinitePresentation ((O' x).ι ≫ pullback.fst (t.app i) (pB x)) := by
    exact inferInstanceAs
      (LocallyOfFinitePresentation ((W x.2 x.1).ι ≫ pullback.fst (t.app i) (p x.2)))
  obtain ⟨m, u, ee, hee⟩ := exists_finiteActualBaseChangedOpenOverlapIsos_at_finiteStage
    D t c q hq hc i pA pB O O' (fun x ↦ eOrig x.1 x.2)
    (fun x ↦ actualAtlasOriginalOpenTransition_ground g U p q E V₀ H₀ hE x.1 x.2)
  let V (j k : U.I₀) := (P D t (p j)).map u ⁻¹ᵁ W j k
  let f (j k : U.I₀) : (V j k).toScheme ⟶ (V k j).toScheme :=
    if h : j = k then eqToHom (by subst k; rfl) else (ee (j, k)).hom
  have fId (j : U.I₀) : f j j = 𝟙 _ := by simp [f]
  have fGround (j k : U.I₀) : f j k ≫ (V k j).ι ≫ pullback.fst (t.app m) (p k) =
      (V j k).ι ≫ pullback.fst (t.app m) (p j) := by
    by_cases h : j = k
    · subst k
      rw [fId, Category.id_comp]
    · have hF : f j k = (ee (j, k)).hom := by simp [f, h]
      rw [hF]
      exact (hee (j, k)).1
  let M : ActualAtlasSpans (D.obj m) U.I₀ :=
    { chart := fun j ↦ pullback (t.app m) (p j)
      overlap := fun j k ↦ (V j k).toScheme
      chartBase := fun j ↦ pullback.fst (t.app m) (p j)
      overlapBase := fun j k ↦ (V j k).ι ≫ pullback.fst (t.app m) (p j)
      inclusion := fun j k ↦ (V j k).ι
      inclusion_ground := fun _ _ ↦ rfl
      inclusion_open := fun _ _ ↦ inferInstance
      transition := f
      transition_ground := fGround }
  let e₀ (j k : U.I₀) := actualAtlasOverlapOpenIso U p q E j k (V₀ j k) (H₀ j k)
  let ref (j k : U.I₀) := actualBaseChangedOpenOverlap_refinementMap D t (p j) c q hq u (W j k)
  let a (j : U.I₀) : U.X j ⟶ M.chart j := (E j).hom ≫ (C D t c q hq (p j)).π.app m
  let b (j k : U.I₀) : pullback (U.f j) (U.f k) ⟶ M.overlap j k :=
    (e₀ j k).hom ≫ ref j k
  have hA (j : U.I₀) : IsPullback (U.f j ≫ g) (a j) (c.π.app m) (M.chartBase j) :=
    (actualBaseChangedAffineTransitionCone_π_isPullback D t (p j) c q hq m).flip.of_iso'
      (E j) (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by rw [Iso.refl_hom, Category.comp_id]; exact hE j)
      (Category.comp_id _).symm (by simp) (by
        exact (Category.id_comp (pullback.fst (t.app m) (p j))).trans
          (Category.comp_id _).symm)
  have hB (j k : U.I₀) : IsPullback (pullback.fst (U.f j) (U.f k) ≫ U.f j ≫ g)
      (b j k) (c.π.app m) (M.overlapBase j k) :=
    (actualBaseChangedOpenOverlap_refinementMap_isPullback D t (p j) c q hq u (W j k)).of_iso'
      (e₀ j k) (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by
        change (e₀ j k).hom ≫ (V₀ j k).ι ≫ pullback.fst q (p j) =
          (pullback.fst (U.f j) (U.f k) ≫ U.f j ≫ g) ≫ 𝟙 _
        rw [actualAtlasOverlapOpenIso_hom_ι_assoc, hE, Category.comp_id])
      (Category.comp_id _).symm (by simp) (by
        change 𝟙 _ ≫ (V j k).ι ≫ pullback.fst (t.app m) (p j) =
          ((V j k).ι ≫ pullback.fst (t.app m) (p j)) ≫ 𝟙 _
        rw [Category.id_comp, Category.comp_id])
  have hRef (j k : U.I₀) : ref j k ≫ (V j k).ι =
      (V₀ j k).ι ≫ (C D t c q hq (p j)).π.app m :=
    ((C D t c q hq (p j)).π.app m).resLE_comp_ι _
  have hL (j k : U.I₀) : b j k ≫ M.inclusion j k = pullback.fst (U.f j) (U.f k) ≫ a j := by
    change ((e₀ j k).hom ≫ ref j k) ≫ (V j k).ι = _
    rw [Category.assoc, hRef, actualAtlasOverlapOpenIso_hom_ι_assoc]
  have hR (j k : U.I₀) : b j k ≫ M.transition j k ≫ M.inclusion k j =
      pullback.snd (U.f j) (U.f k) ≫ a k := by
    change b j k ≫ f j k ≫ (V k j).ι = _
    by_cases h : j = k
    · subst k
      rw [fId, Category.id_comp, ← fst_eq_snd_of_mono_eq]
      exact hL j j
    · have hF : f j k = (ee (j, k)).hom := by simp [f, h]
      have H : ref j k ≫ (ee (j, k)).hom = (eOrig j k).hom ≫ ref k j := (hee (j, k)).2
      calc
        _ = (e₀ j k).hom ≫ (eOrig j k).hom ≫ ref k j ≫ (V k j).ι := by
          change ((e₀ j k).hom ≫ ref j k) ≫ f j k ≫ (V k j).ι = _
          rw [hF, Category.assoc, reassoc_of% H]
        _ = (pullbackSymmetry (U.f j) (U.f k)).hom ≫
            (e₀ k j).hom ≫ (V₀ k j).ι ≫ (C D t c q hq (p k)).π.app m := by
          rw [hRef, actualAtlasOriginalOpenTransition_readout_assoc]
        _ = _ := by
          rw [actualAtlasOverlapOpenIso_hom_ι_assoc, pullbackSymmetry_hom_comp_fst_assoc]
  refine ⟨m, M, ⟨ActualAtlasCoverComparison.ofCartesian (c.π.app m) g U M a hA b hB hL hR⟩,
    ?_, fId, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    change IsIso (V j j).ι
    have H : V j j = ⊤ := by
      change (P D t (p j)).map u ⁻¹ᵁ W j j = ⊤
      rw [hTop, Scheme.Hom.preimage_top]
    rw [H]
    exact (Scheme.topIso _).isIso_hom
  · intro j
    exact MorphismProperty.pullback_fst _ _ (hQ j)
  · rintro ⟨j, k, l⟩
    change QuasiCompact (pullback.fst (V j k).ι (V j l).ι ≫ (V j k).ι ≫
      pullback.fst (t.app m) (p j))
    have _ : NoetherianSpace ↥((P D t (p j)).obj m) :=
      inferInstanceAs (NoetherianSpace ↥(pullback (t.app m) (p j)))
    have _ : NoetherianSpace ↥(V j k).toScheme :=
      (V j k).ι.isOpenEmbedding.isEmbedding.isInducing.noetherianSpace
    have _ : NoetherianSpace ↥(pullback (V j k).ι (V j l).ι) :=
      (pullback.fst (V j k).ι (V j l).ι).isOpenEmbedding.isEmbedding.isInducing.noetherianSpace
    infer_instance
  · rintro ⟨j, k, l⟩
    change QuasiSeparated (pullback.fst (V j k).ι (V j l).ι ≫ (V j k).ι ≫
      pullback.fst (t.app m) (p j))
    infer_instance
  · rintro ⟨j, k, l⟩
    change LocallyOfFinitePresentation (pullback.fst (V j k).ι (V j l).ι ≫ (V j k).ι ≫
      pullback.fst (t.app m) (p j))
    infer_instance
  · intro j k
    exact inferInstanceAs (LocallyOfFiniteType ((V j k).ι ≫ pullback.fst (t.app m) (p j)))


/-- The original scheme's charts and actual pairwise overlaps have one
finite-stage model, with the original overlap projections preserved. -/
theorem exists_actualAtlasSpans_at_finiteStage
    [Finite U.I₀] [∀ {i j : I} (u : i ⟶ j), IsAffineHom (D.map u)]
    [∀ i : I, CompactSpace ↥(D.obj i)] [∀ i : I, QuasiSeparatedSpace (D.obj i)]
    [∀ j k, CompactSpace ↥(pullback (U.f j) (U.f k))]
    [∀ i j, NoetherianSpace ↥(pullback (t.app i) (p j))]
    [∀ j, Smooth (p j)] [∀ j, IsAffineHom (p j)]
    (hc : IsLimit c) (E : ∀ j, U.X j ≅ pullback q (p j))
    (hE : ∀ j, (E j).hom ≫ pullback.fst q (p j) = U.f j ≫ g) :
    ∃ (i : I) (M : ActualAtlasSpans (D.obj i) U.I₀),
      Nonempty (ActualAtlasCoverComparison g U (M.baseChange (c.π.app i))) ∧
      (∀ j, IsIso (M.inclusion j j)) ∧ (∀ j, M.transition j j = 𝟙 _) ∧
      (∀ j, Smooth (M.chartBase j)) ∧
      (∀ x, QuasiCompact (M.tripleBaseAt x)) ∧
      (∀ x, QuasiSeparated (M.tripleBaseAt x)) ∧
      (∀ x, LocallyOfFinitePresentation (M.tripleBaseAt x)) ∧
      (∀ j k, LocallyOfFiniteType (M.overlapBase j k)) := by
  have _ (j : U.I₀) : LocallyOfFinitePresentation (p j) := inferInstance
  exact exists_actualAtlasSpans_with_property_at_finiteStage D t c q hq g U p @Smooth
    (fun _ ↦ inferInstance) hc E hE

end WP.AlgebraicGeometry.MarkedCurves
