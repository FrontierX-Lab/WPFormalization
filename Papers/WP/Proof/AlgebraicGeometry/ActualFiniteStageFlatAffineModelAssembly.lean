import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteStageEtaleOverlapMap
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteStageNodalChartCover

/-! Original jointly surjective étale maps with flat source models
supply flatness of the actual proper model at a later coefficient stage. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

variable {I J : Type} [Category.{0} I] [IsCofiltered I] [Finite J]
  {S Y : Scheme.{0}} (D : I ⥤ Scheme.{0}) (t : D ⟶ (Functor.const I).obj S)
  (p : Y ⟶ S) {X : J → Scheme.{0}} (r : ∀ l, X l ⟶ S)
  (c : Cone D) (q : c.pt ⟶ S) (hq : ∀ i, c.π.app i ≫ t.app i = q)

private abbrev L := actualBaseChangedAffineTransitionCone D t p c q hq
private abbrev A (l : J) := actualBaseChangedAffineTransitionCone D t (r l) c q hq

include hq

set_option maxHeartbeats 1800000 in
-- The proof checks both projections after refinement of the finite chart family.
/-- The original jointly surjective étale family is recovered from
the actual étale chart maps at one common finite coefficient stage. -/
theorem exists_actualFiniteStageEtaleChartFamilyFromOriginalModels
    [∀ i, IsAffine (D.obj i)] [∀ i, IsLocallyNoetherian (D.obj i)]
    [∀ {i j : I} (u : i ⟶ j), IsAffineHom (D.map u)]
    [LocallyOfFinitePresentation p]
    [∀ l, QuasiCompact (r l)] [∀ l, QuasiSeparated (r l)]
    [∀ l, LocallyOfFinitePresentation (r l)] (hc : IsLimit c)
    (f : ∀ l, pullback q (r l) ⟶ pullback q p)
    (hF : ∀ l, f l ≫ pullback.fst q p = pullback.fst q (r l))
    [∀ l, Etale (f l)]
    (hCover : ∀ x : ↥(pullback q p), ∃ l, x ∈ Set.range (f l)) :
    ∃ (k : I) (a : ∀ l, pullback (t.app k) (r l) ⟶ pullback (t.app k) p),
      (∀ l, Etale (a l)) ∧
      (∀ l, a l ≫ pullback.fst (t.app k) p = pullback.fst (t.app k) (r l)) ∧
      (∀ l, (A D t r c q hq l).π.app k ≫ a l = f l ≫ (L D t p c q hq).π.app k) ∧
      (∀ x : ↥(pullback q p), ∃ l, (L D t p c q hq).π.app k x ∈ Set.range (a l)) := by
  classical
  let _ := Fintype.ofFinite J
  choose i g hg hBase H using fun l : J ↦
    exists_actualBaseChangedEtaleOverlapMap_at_finiteStage
      D t p (r l) c q hq hc (f l) (hF l)
  obtain ⟨k, hk⟩ := IsCofiltered.inf_objs_exists (Finset.univ.image i)
  let u (l : J) : k ⟶ i l := (hk (Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩)).some
  let g' (l : J) := actualBaseChangedOverlapMap_refine D t (r l) p (u l) (g l) (hBase l)
  have hEtale (l : J) : Etale (g' l) := MorphismProperty.of_isPullback
    (actualBaseChangedOverlapMap_refine_isPullback D t p (r l) (u l) (g l) (hBase l)).flip (hg l)
  have hRead (l : J) : (A D t r c q hq l).π.app k ≫ g' l =
      f l ≫ (L D t p c q hq).π.app k :=
    actualBaseChangedOverlapMap_refine_comparison D t (r l) p c q hq
      (u l) (g l) (hBase l) (f l) (hF l) (H l)
  have hCover' (x : ↥(pullback q p)) :
      ∃ l, (L D t p c q hq).π.app k x ∈ Set.range (g' l) := by
    obtain ⟨l, y, rfl⟩ := hCover x
    refine ⟨l, (A D t r c q hq l).π.app k y, ?_⟩
    exact congrArg (fun z : pullback q (r l) ⟶ pullback (t.app k) p ↦ z y) (hRead l)
  exact ⟨k, g', hEtale,
    fun l ↦ actualBaseChangedOverlapMap_refine_fst D t (r l) p (u l) (g l) (hBase l),
    hRead, hCover'⟩

/-- A genuinely jointly surjective original étale family with flat
source models yields flatness of one actual scalar refinement of a
proper curve model. The curve model is the already chosen one. -/
theorem exists_actualFiniteStageFlat_of_originalEtaleFlatModels
    [∀ i, IsAffine (D.obj i)] [∀ i, IsLocallyNoetherian (D.obj i)]
    [∀ {i j : I} (u : i ⟶ j), IsAffineHom (D.map u)]
    [IsProper p] [LocallyOfFinitePresentation p]
    [∀ l, QuasiCompact (r l)] [∀ l, QuasiSeparated (r l)]
    [∀ l, LocallyOfFinitePresentation (r l)] [∀ l, Flat (r l)] (hc : IsLimit c)
    (f : ∀ l, pullback q (r l) ⟶ pullback q p)
    (hF : ∀ l, f l ≫ pullback.fst q p = pullback.fst q (r l))
    [∀ l, Etale (f l)]
    (hCover : ∀ x : ↥(pullback q p), ∃ l, x ∈ Set.range (f l)) :
    ∃ k : I, Flat (pullback.fst (t.app k) p) := by
  obtain ⟨k, a, hEtale, hBase, _, hCover'⟩ :=
    exists_actualFiniteStageEtaleChartFamilyFromOriginalModels D t p r c q hq hc f hF hCover
  have hFlat (l : J) : Flat (a l ≫ pullback.fst (t.app k) p) := by
    rw [hBase]
    infer_instance
  let _ (j : I) : CompactSpace ↥(pullback (t.app j) p) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.fst (t.app j) p)
  exact exists_actualFiniteStageFlat_of_etaleChartCover p D t c q hq hc k
    (fun l ↦ pullback (t.app k) (r l)) a hEtale hFlat hCover'

/-- Actual flat nodal source models supply a flat scalar refinement
of the chosen proper model with nodal geometric fibres. -/
theorem exists_actualFiniteStageFlatNodal_of_originalEtaleFlatNodalModels
    [∀ i, IsAffine (D.obj i)] [∀ i, IsLocallyNoetherian (D.obj i)]
    [∀ {i j : I} (u : i ⟶ j), IsAffineHom (D.map u)]
    [IsProper p] [LocallyOfFinitePresentation p]
    [∀ l, QuasiCompact (r l)] [∀ l, QuasiSeparated (r l)]
    [∀ l, LocallyOfFinitePresentation (r l)] [∀ l, Flat (r l)] (hc : IsLimit c)
    (f : ∀ l, pullback q (r l) ⟶ pullback q p)
    (hF : ∀ l, f l ≫ pullback.fst q p = pullback.fst q (r l))
    [∀ l, Etale (f l)]
    (hCover : ∀ x : ↥(pullback q p), ∃ l, x ∈ Set.range (f l))
    (hNodal : ∀ l, HasActualNodalFieldFibres (r l)) :
    ∃ k : I, Flat (pullback.fst (t.app k) p) ∧
      HasActualNodalFieldFibres (pullback.fst (t.app k) p) := by
  obtain ⟨k, a, hEtale, hBase, _, hCover'⟩ :=
    exists_actualFiniteStageEtaleChartFamilyFromOriginalModels D t p r c q hq hc f hF hCover
  have hFlat (l : J) : Flat (a l ≫ pullback.fst (t.app k) p) := by
    rw [hBase]
    infer_instance
  have hN (l : J) : HasActualNodalFieldFibres (a l ≫ pullback.fst (t.app k) p) := by
    rw [hBase]
    exact actualNodalFieldFibres_pullback_fst (r l) (t.app k) (hNodal l)
  let _ (j : I) : CompactSpace ↥(pullback (t.app j) p) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.fst (t.app j) p)
  exact exists_actualFiniteStageFlatNodal_of_etaleChartCover p D t c q hq hc k
    (fun l ↦ pullback (t.app k) (r l)) a hEtale hFlat hN hCover'

end WP.AlgebraicGeometry.MarkedCurves
