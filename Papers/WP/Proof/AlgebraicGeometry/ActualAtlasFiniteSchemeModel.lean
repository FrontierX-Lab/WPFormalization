import Papers.WP.Proof.AlgebraicGeometry.ActualAtlasCoverComparison
import Papers.WP.Proof.AlgebraicGeometry.ActualAtlasTripleEquationDescent
import Papers.WP.Proof.AlgebraicGeometry.ActualOpenAtlasGluing
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! A smooth actual finite atlas whose charts and pairwise overlaps have
descended produces a genuine finite-stage scheme model. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {I : Type} [Category.{0} I] [IsCofiltered I] {S X : Scheme.{0}}
  (D : I ⥤ Scheme.{0}) (t : D ⟶ (Functor.const I).obj S)
  (c : Cone D) (q : c.pt ⟶ S) (hq : ∀ i, c.π.app i ≫ t.app i = q)
  (p : X ⟶ c.pt) (U : X.OpenCover.{0})
  (P : ActualAtlasSpans S U.I₀)

private abbrev C {Y : Scheme.{0}} (h : Y ⟶ S) :=
  actualBaseChangedAffineTransitionCone D t h c q hq

include t hq

/-- Once the actual pairwise chart identifications have descended, the
whole original scheme is the scalar extension of a genuine model over
a finite stage with the same chartwise property. -/
theorem exists_actualFiniteAtlasSchemeModel_with_property
    (Q : MorphismProperty Scheme.{0}) [MorphismProperty.IsStableUnderBaseChange Q]
    [IsZariskiLocalAtSource Q]
    [Finite U.I₀]
    [∀ {i j : I} (u : i ⟶ j), IsAffineHom (D.map u)]
    [∀ i : I, CompactSpace ↥(D.obj i)] [∀ i : I, QuasiSeparatedSpace (D.obj i)]
    [∀ x, QuasiCompact (P.tripleBaseAt x)]
    [∀ x, QuasiSeparated (P.tripleBaseAt x)]
    [∀ x, LocallyOfFinitePresentation (P.tripleBaseAt x)]
    [∀ j k, LocallyOfFiniteType (P.overlapBase j k)]
    (hQ : ∀ j, Q (P.chartBase j))
    (hc : IsLimit c) (H : ActualAtlasCoverComparison p U (P.baseChange q))
    (hDiag : ∀ i, IsIso (P.inclusion i i))
    (hDiagId : ∀ i, P.transition i i = 𝟙 _) :
    ∃ (i : I) (Y : Scheme.{0}) (pY : Y ⟶ D.obj i) (E : X ≅ pullback (c.π.app i) pY),
      Q pY ∧ E.hom ≫ pullback.fst (c.π.app i) pY = p := by
  obtain ⟨i, b, hf, hk, _⟩ := P.exists_actualAtlasTripleCompatibility_at_finiteStage
    D t c q hq hc H.tripleMap (fun x => H.tripleMap_ground x.1 x.2.1 x.2.2)
    (fun x => H.tripleMap_fac x.1 x.2.1 x.2.2)
    (fun x => H.tripleMap_cocycle x.1 x.2.1 x.2.2)
  let P' := P.baseChange (t.app i)
  let A := P.glueDataOfScalarTriples b hDiag hDiagId hf hk
  have hGround (j k : U.I₀) : A.f j k ≫ P'.chartBase j =
      A.t j k ≫ A.f k j ≫ P'.chartBase k := by
    change P'.inclusion j k ≫ P'.chartBase j = P'.transition j k ≫
      P'.inclusion k j ≫ P'.chartBase k
    rw [P'.inclusion_ground, P'.inclusion_ground, P'.transition_ground]
  let pY := actualGlueData_groundMap A P'.chartBase hGround
  have hP (j : U.I₀) : A.ι j ≫ pY = P'.chartBase j :=
    actualGlueData_ι_groundMap A P'.chartBase hGround j
  let e := H.chartIso
  let a (j : U.I₀) := (e j).hom ≫ (C D t c q hq (P.chartBase j)).π.app i
  let k (j k : U.I₀) := (H.overlapIso j k).hom ≫
    (C D t c q hq (P.overlapBase j k)).π.app i
  have hA (j : U.I₀) : IsPullback (U.f j ≫ p) (a j) (c.π.app i) (A.ι j ≫ pY) := by
    rw [hP j]
    exact (actualBaseChangedAffineTransitionCone_π_isPullback
      D t (P.chartBase j) c q hq i).flip.of_iso'
        (e j) (Iso.refl _) (Iso.refl _) (Iso.refl _)
        (by rw [Iso.refl_hom, Category.comp_id]; exact H.chart_ground j)
        (Category.comp_id _).symm (by simp) (by
          simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
          rfl)
  have hK (j k' : U.I₀) : IsPullback (pullback.fst (U.f j) (U.f k') ≫ U.f j ≫ p)
      (k j k') (c.π.app i) (A.f j k' ≫ A.ι j ≫ pY) := by
    rw [hP j, show A.f j k' ≫ P'.chartBase j = P'.overlapBase j k' from P'.inclusion_ground j k']
    exact (actualBaseChangedAffineTransitionCone_π_isPullback
      D t (P.overlapBase j k') c q hq i).flip.of_iso'
        (H.overlapIso j k') (Iso.refl _) (Iso.refl _) (Iso.refl _)
        (by rw [Iso.refl_hom, Category.comp_id]; exact H.overlapIso_ground j k')
        (Category.comp_id _).symm (by simp) (by
          simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
          rfl)
  have nIncl (j k' : U.I₀) : (C D t c q hq (P.overlapBase j k')).π.app i ≫
      P'.inclusion j k' = (P.baseChange q).inclusion j k' ≫
        (C D t c q hq (P.chartBase j)).π.app i :=
    actualBaseChangedAffineTransitionCone_scalarChartMap D t _ _ _
      (P.inclusion_ground j k') c q hq i
  have nTrans (j k' : U.I₀) : (C D t c q hq (P.overlapBase j k')).π.app i ≫
      P'.transition j k' = (P.baseChange q).transition j k' ≫
        (C D t c q hq (P.overlapBase k' j)).π.app i :=
    actualBaseChangedAffineTransitionCone_scalarChartMap D t _ _ _
      (P.transition_ground j k') c q hq i
  have h₁ (j k' : U.I₀) : k j k' ≫ A.f j k' = pullback.fst (U.f j) (U.f k') ≫ a j := by
    change ((H.overlapIso j k').hom ≫ _) ≫ P'.inclusion j k' = _
    rw [Category.assoc, nIncl, ← Category.assoc, H.overlap_left, Category.assoc]
  have h₂ (j k' : U.I₀) : k j k' ≫ (A.t j k' ≫ A.f k' j) =
      pullback.snd (U.f j) (U.f k') ≫ a k' := by
    change ((H.overlapIso j k').hom ≫ _) ≫ P'.transition j k' ≫ P'.inclusion k' j = _
    rw [Category.assoc, reassoc_of% nTrans j k', nIncl, ← reassoc_of% H.overlap_right j k']
  obtain ⟨E, hE, _⟩ := exists_actualSchemeIso_baseChange_gluedAtlas (c.π.app i) A pY p
    U (Equiv.refl U.I₀) a hA k hK h₁ h₂
  refine ⟨i, A.glued, pY, E, ?_, hE⟩
  apply IsZariskiLocalAtSource.of_openCover (P := Q) A.openCover
  intro j
  change Q (A.ι j ≫ pY)
  rw [hP j]
  exact MorphismProperty.pullback_fst _ _ (hQ j)


/-- Once the actual pairwise chart identifications have descended, the
whole original smooth scheme is the scalar extension of a genuine
smooth model over a finite stage. -/
theorem exists_actualFiniteAtlasSmoothSchemeModel
    [Finite U.I₀]
    [∀ {i j : I} (u : i ⟶ j), IsAffineHom (D.map u)]
    [∀ i : I, CompactSpace ↥(D.obj i)] [∀ i : I, QuasiSeparatedSpace (D.obj i)]
    [∀ x, QuasiCompact (P.tripleBaseAt x)]
    [∀ x, QuasiSeparated (P.tripleBaseAt x)]
    [∀ x, LocallyOfFinitePresentation (P.tripleBaseAt x)]
    [∀ j k, LocallyOfFiniteType (P.overlapBase j k)]
    [∀ j, Smooth (P.chartBase j)]
    (hc : IsLimit c) (H : ActualAtlasCoverComparison p U (P.baseChange q))
    (hDiag : ∀ i, IsIso (P.inclusion i i))
    (hDiagId : ∀ i, P.transition i i = 𝟙 _) :
    ∃ (i : I) (Y : Scheme.{0}) (pY : Y ⟶ D.obj i) (E : X ≅ pullback (c.π.app i) pY),
      Smooth pY ∧ E.hom ≫ pullback.fst (c.π.app i) pY = p :=
  exists_actualFiniteAtlasSchemeModel_with_property D t c q hq p U P @Smooth
    (fun _ ↦ inferInstance) hc H hDiag hDiagId

end WP.AlgebraicGeometry.MarkedCurves
