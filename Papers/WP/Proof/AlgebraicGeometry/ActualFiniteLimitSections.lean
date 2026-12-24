import Papers.WP.Proof.AlgebraicGeometry.ActualBaseChangedAffineTransitionLimit

/-! Actual sections of a scalar extension descend simultaneously and
retain their original transition readout. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {I : Type} [Category.{0} I] [IsCofiltered I] {S Y : Scheme.{0}}
  (D : I ⥤ Scheme.{0}) (t : D ⟶ (Functor.const I).obj S)
  (c : Cone D) (q : c.pt ⟶ S) (hq : ∀ i, c.π.app i ≫ t.app i = q)
  (p : Y ⟶ S) [LocallyOfFinitePresentation p]

/-- A finite family of sections of a fixed scheme after scalar extension
has sections over a common finite stage, with the original comparison. -/
theorem exists_actualSections_at_finiteStage
    [∀ {i j : I} (u : i ⟶ j), IsAffineHom (D.map u)]
    [∀ i, CompactSpace ↥(D.obj i)] [∀ i, QuasiSeparatedSpace ↥(D.obj i)]
    (hc : IsLimit c) {J : Type} [Finite J]
    (σ : J → (c.pt ⟶ pullback q p))
    (hσ : ∀ j, σ j ≫ pullback.fst q p = 𝟙 _) :
    ∃ (i : I) (τ : J → (D.obj i ⟶ pullback (t.app i) p)),
      (∀ j, τ j ≫ pullback.fst (t.app i) p = 𝟙 _) ∧
      ∀ j, σ j ≫ (actualBaseChangedAffineTransitionCone D t p c q hq).π.app i =
        c.π.app i ≫ τ j := by
  let m (j : J) := σ j ≫ pullback.snd q p
  have hm (j : J) : m j ≫ p = q := by
    change (σ j ≫ pullback.snd q p) ≫ p = q
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, hσ, Category.id_comp]
  have H (j : J) : c.π ≫ t = (Functor.const I).map (m j ≫ p) := by
    ext i
    exact (hq i).trans (hm j).symm
  have _ (_ : J) : LocallyOfFinitePresentation p := inferInstance
  obtain ⟨i, b, hb⟩ := exists_finiteMorphisms_descend_on_affineTransitionLimit
    (fun _ : J ↦ D) (fun _ ↦ t) (fun _ ↦ c) (fun _ ↦ hc) (fun _ ↦ Y) (fun _ ↦ p) m H
  let τ (j : J) : D.obj i ⟶ pullback (t.app i) p :=
    pullback.lift (𝟙 _) (b j) (by rw [Category.id_comp, (hb j).2])
  have hτ (j : J) : τ j ≫ pullback.fst (t.app i) p = 𝟙 _ := pullback.lift_fst _ _ _
  refine ⟨i, τ, hτ, fun j ↦ ?_⟩
  apply pullback.hom_ext
  · have h : (actualBaseChangedAffineTransitionCone D t p c q hq).π.app i ≫
        pullback.fst (t.app i) p = pullback.fst q p ≫ c.π.app i :=
      pullback.lift_fst _ _ _
    rw [Category.assoc, Category.assoc, h, hτ, ← Category.assoc, hσ, Category.id_comp,
      Category.comp_id]
  · have h : (actualBaseChangedAffineTransitionCone D t p c q hq).π.app i ≫
        pullback.snd (t.app i) p = pullback.snd q p := pullback.lift_snd _ _ _
    rw [Category.assoc, Category.assoc, h,
      show τ j ≫ pullback.snd (t.app i) p = b j from pullback.lift_snd _ _ _]
    exact (hb j).1.symm

include hq in
/-- A given Cartesian scalar comparison also descends together with a
finite family of genuine sections of the original scheme. -/
theorem exists_actualMarkedSchemeModel_at_finiteStage
    [∀ {i j : I} (u : i ⟶ j), IsAffineHom (D.map u)]
    [∀ i, CompactSpace ↥(D.obj i)] [∀ i, QuasiSeparatedSpace ↥(D.obj i)]
    (hc : IsLimit c) {X : Scheme.{0}} (g : X ⟶ c.pt) (E : X ≅ pullback q p)
    (hE : E.hom ≫ pullback.fst q p = g) {J : Type} [Finite J]
    (σ : J → (c.pt ⟶ X)) (hσ : ∀ j, σ j ≫ g = 𝟙 _) :
    ∃ (i : I) (τ : J → (D.obj i ⟶ pullback (t.app i) p))
      (E' : X ≅ pullback (c.π.app i) (pullback.fst (t.app i) p)),
      E'.hom ≫ pullback.fst _ _ = g ∧
      (∀ j, τ j ≫ pullback.fst (t.app i) p = 𝟙 _) ∧
      ∀ j, σ j ≫ E'.hom ≫ pullback.snd _ _ = c.π.app i ≫ τ j := by
  let a (j : J) := σ j ≫ E.hom
  have ha (j : J) : a j ≫ pullback.fst q p = 𝟙 _ := by
    change (σ j ≫ E.hom) ≫ pullback.fst q p = _
    rw [Category.assoc, hE, hσ]
  obtain ⟨i, τ, hτ, hCmp⟩ := exists_actualSections_at_finiteStage D t c q hq p hc a ha
  let L := (actualBaseChangedAffineTransitionCone_π_isPullback D t p c q hq i).flip
  refine ⟨i, τ, E ≪≫ L.isoPullback, ?_, hτ, fun j ↦ ?_⟩
  · rw [Iso.trans_hom, Category.assoc, L.isoPullback_hom_fst, hE]
  · rw [Iso.trans_hom, Category.assoc E.hom, L.isoPullback_hom_snd]
    exact (Category.assoc _ _ _).symm.trans (hCmp j)

end WP.AlgebraicGeometry.MarkedCurves
