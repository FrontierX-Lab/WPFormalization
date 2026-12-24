import Papers.WP.Proof.AlgebraicGeometry.ActualAtlasFiniteSchemeModel
import Papers.WP.Proof.AlgebraicGeometry.ActualAtlasStageOpenOverlapModel

/-! The actual affine chart models and the exact original cover determine
a whole smooth scheme model at a finite coefficient stage. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

variable {I : Type} [Category.{0} I] [IsCofiltered I] {S X : Scheme.{0}}
  (D : I ⥤ Scheme.{0}) (t : D ⟶ (Functor.const I).obj S)
  (c : Cone D) (q : c.pt ⟶ S) (hq : ∀ i, c.π.app i ≫ t.app i = q)
  (g : X ⟶ c.pt) (U : X.OpenCover.{0}) {A : U.I₀ → Scheme.{0}} (p : ∀ j, A j ⟶ S)

private def earlierStage (i : I) : (Over.forget i ⋙ D) ⟶
    (Functor.const (Over i)).obj (D.obj i) where
  app j := D.map j.hom
  naturality := by
    intro j k f
    change D.map f.left ≫ D.map k.hom = D.map j.hom ≫ 𝟙 _
    rw [← Functor.map_comp, Over.w, Category.comp_id]

include t hq

/-- A finite original atlas with actual finitely presented affine chart models
produces a whole scheme at a finite stage, with its exact
scalar-extension comparison over the original base. -/
theorem exists_actualSchemeModel_with_property_of_finiteAffineChartModels
    (Q : MorphismProperty Scheme.{0}) [MorphismProperty.IsStableUnderBaseChange Q]
    [IsZariskiLocalAtSource Q]
    [Finite U.I₀] [∀ {i j : I} (u : i ⟶ j), IsAffineHom (D.map u)]
    [∀ i : I, IsNoetherian (D.obj i)]
    [∀ j k, CompactSpace ↥(pullback (U.f j) (U.f k))]
    [∀ j, LocallyOfFinitePresentation (p j)] [∀ j, IsAffineHom (p j)]
    (hQ : ∀ j, Q (p j))
    (hc : IsLimit c) (E : ∀ j, U.X j ≅ pullback q (p j))
    (hE : ∀ j, (E j).hom ≫ pullback.fst q (p j) = U.f j ≫ g) :
    ∃ (i : I) (Y : Scheme.{0}) (pY : Y ⟶ D.obj i) (e : X ≅ pullback (c.π.app i) pY),
      Q pY ∧ e.hom ≫ pullback.fst (c.π.app i) pY = g := by
  have _ (i : I) (j : U.I₀) : NoetherianSpace ↥(pullback (t.app i) (p j)) := by
    have _ : CompactSpace ↥(pullback (t.app i) (p j)) :=
      QuasiCompact.compactSpace_of_compactSpace (pullback.fst (t.app i) (p j))
    have _ : IsNoetherian (pullback (t.app i) (p j)) := {}
    infer_instance
  obtain ⟨m, M, ⟨H⟩, hId, hT, hSm, hQC, hQS, hFP, hFT⟩ :=
    exists_actualAtlasSpans_with_property_at_finiteStage D t c q hq g U p Q hQ hc E hE
  let D' := Over.forget m ⋙ D
  let t' := earlierStage D m
  let c' := c.whisker (Over.forget m)
  let q' := c.π.app m
  have hq' (j : Over m) : c'.π.app j ≫ t'.app j = q' := c.w j.hom
  let hc' : IsLimit c' := (Functor.Initial.isLimitWhiskerEquiv (Over.forget m) c).symm hc
  have _ {i j : Over m} (u : i ⟶ j) : IsAffineHom (D'.map u) :=
    inferInstanceAs (IsAffineHom (D.map u.left))
  have _ (j : Over m) : CompactSpace ↥(D'.obj j) :=
    inferInstanceAs (CompactSpace ↥(D.obj j.left))
  have _ (j : Over m) : QuasiSeparatedSpace ↥(D'.obj j) :=
    inferInstanceAs (QuasiSeparatedSpace ↥(D.obj j.left))
  obtain ⟨i, Y, pY, e, hSm', he⟩ := exists_actualFiniteAtlasSchemeModel_with_property
    D' t' c' q' hq' g U M Q hSm hc' H hId hT
  exact ⟨i.left, Y, pY, e, hSm', he⟩


/-- A finite original atlas with actual affine smooth chart models
produces a whole smooth scheme at a finite stage, with its exact
scalar-extension comparison over the original base. -/
theorem exists_actualSmoothSchemeModel_of_finiteAffineChartModels
    [Finite U.I₀] [∀ {i j : I} (u : i ⟶ j), IsAffineHom (D.map u)]
    [∀ i : I, IsNoetherian (D.obj i)]
    [∀ j k, CompactSpace ↥(pullback (U.f j) (U.f k))]
    [∀ j, Smooth (p j)] [∀ j, IsAffineHom (p j)]
    (hc : IsLimit c) (E : ∀ j, U.X j ≅ pullback q (p j))
    (hE : ∀ j, (E j).hom ≫ pullback.fst q (p j) = U.f j ≫ g) :
    ∃ (i : I) (Y : Scheme.{0}) (pY : Y ⟶ D.obj i) (e : X ≅ pullback (c.π.app i) pY),
      Smooth pY ∧ e.hom ≫ pullback.fst (c.π.app i) pY = g := by
  have _ (j : U.I₀) : LocallyOfFinitePresentation (p j) := inferInstance
  exact exists_actualSchemeModel_with_property_of_finiteAffineChartModels D t c q hq g U p @Smooth
    (fun _ ↦ inferInstance) hc E hE

end WP.AlgebraicGeometry.MarkedCurves
