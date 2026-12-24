import Papers.WP.Proof.AlgebraicGeometry.ActualBaseChangedOverlapMapEqualityDescent

/-! The mutually inverse maps identifying the two original overlap charts
descend to a genuine finite-stage isomorphism over the same base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {I : Type} [Category.{0} I] {S A B : Scheme.{0}}
  (D : I ⥤ Scheme.{0}) (t : D ⟶ (Functor.const I).obj S)
  (p : A ⟶ S) (r : B ⟶ S)

private abbrev P := actualBaseChangedAffineTransitionDiagram D t p
private abbrev C := actualBaseChangedAffineTransitionCone D t p

private theorem actualBaseChangedOverlapMap_refine_twoSteps
    {i j k : I} (w : k ⟶ j) (v : j ⟶ i)
    (a : pullback (t.app i) p ⟶ pullback (t.app i) r)
    (ha : a ≫ pullback.fst (t.app i) r = pullback.fst (t.app i) p) :
    actualBaseChangedOverlapMap_refine D t p r (w ≫ v) a ha =
      actualBaseChangedOverlapMap_refine D t p r w
        (actualBaseChangedOverlapMap_refine D t p r v a ha)
        (actualBaseChangedOverlapMap_refine_fst D t p r v a ha) := by
  apply pullback.hom_ext
  · rw [actualBaseChangedOverlapMap_refine_fst, actualBaseChangedOverlapMap_refine_fst]
  · rw [actualBaseChangedOverlapMap_refine_snd, actualBaseChangedOverlapMap_refine_snd,
      actualBaseChangedOverlapMap_refine_snd, Functor.map_comp, Category.assoc]

private theorem actualBaseChangedOverlapMap_refine_preserves_id
    {i j k : I} (w : k ⟶ j) (v : j ⟶ i)
    (a : pullback (t.app i) p ⟶ pullback (t.app i) p)
    (ha : a ≫ pullback.fst (t.app i) p = pullback.fst (t.app i) p)
    (h : actualBaseChangedOverlapMap_refine D t p p v a ha = 𝟙 _) :
    actualBaseChangedOverlapMap_refine D t p p (w ≫ v) a ha = 𝟙 _ := by
  rw [actualBaseChangedOverlapMap_refine_twoSteps]
  apply pullback.hom_ext
  · rw [actualBaseChangedOverlapMap_refine_fst, Category.id_comp]
  · simp only [actualBaseChangedOverlapMap_refine_snd, h, Category.id_comp]
    exact pullback.lift_snd _ _ _

variable [IsCofiltered I] (c : Cone D) (q : c.pt ⟶ S) (hq : ∀ i, c.π.app i ≫ t.app i = q)

/-- An isomorphism between the two original scalar extensions is the scalar
extension of a genuine isomorphism over one common later base stage. -/
theorem exists_actualBaseChangedOverlapIso_at_finiteStage
    [∀ {i j : I} (u : i ⟶ j), IsAffineHom (D.map u)]
    [∀ i : I, CompactSpace ↥(D.obj i)] [∀ i : I, QuasiSeparatedSpace (D.obj i)]
    [QuasiCompact p] [QuasiSeparated p] [LocallyOfFinitePresentation p]
    [QuasiCompact r] [QuasiSeparated r] [LocallyOfFinitePresentation r] (hc : IsLimit c)
    (e : pullback q p ≅ pullback q r)
    (he : e.hom ≫ pullback.fst q r = pullback.fst q p) :
    ∃ (i : I) (f : pullback (t.app i) p ≅ pullback (t.app i) r),
      f.hom ≫ pullback.fst (t.app i) r = pullback.fst (t.app i) p ∧
        (C D t p c q hq).π.app i ≫ f.hom = e.hom ≫ (C D t r c q hq).π.app i := by
  let F := C D t p c q hq
  let G := C D t r c q hq
  have he' : e.inv ≫ pullback.fst q p = pullback.fst q r := by
    rw [← he, e.inv_hom_id_assoc]
  obtain ⟨i, a₀, ha₀, H₀⟩ := exists_actualBaseChangedOverlapMap_at_finiteStage
    D t p r c q hq hc e.hom he
  obtain ⟨j, b₀, hb₀, K₀⟩ := exists_actualBaseChangedOverlapMap_at_finiteStage
    D t r p c q hq hc e.inv he'
  let k := IsCofiltered.min i j
  let u := IsCofiltered.minToLeft i j
  let v := IsCofiltered.minToRight i j
  let a := actualBaseChangedOverlapMap_refine D t p r u a₀ ha₀
  let b := actualBaseChangedOverlapMap_refine D t r p v b₀ hb₀
  have ha : a ≫ pullback.fst (t.app k) r = pullback.fst (t.app k) p :=
    actualBaseChangedOverlapMap_refine_fst D t p r u a₀ ha₀
  have hb : b ≫ pullback.fst (t.app k) p = pullback.fst (t.app k) r :=
    actualBaseChangedOverlapMap_refine_fst D t r p v b₀ hb₀
  have H : F.π.app k ≫ a = e.hom ≫ G.π.app k :=
    actualBaseChangedOverlapMap_refine_comparison D t p r c q hq u a₀ ha₀ e.hom he H₀
  have K : G.π.app k ≫ b = e.inv ≫ F.π.app k :=
    actualBaseChangedOverlapMap_refine_comparison D t r p c q hq v b₀ hb₀ e.inv he' K₀
  have hab : (a ≫ b) ≫ pullback.fst (t.app k) p = pullback.fst (t.app k) p := by
    rw [Category.assoc, hb, ha]
  have hba : (b ≫ a) ≫ pullback.fst (t.app k) r = pullback.fst (t.app k) r := by
    rw [Category.assoc, ha, hb]
  have HA : F.π.app k ≫ (a ≫ b) = F.π.app k ≫ 𝟙 _ := by
    rw [← Category.assoc, H, Category.assoc, K, e.hom_inv_id_assoc, Category.comp_id]
  have HB : G.π.app k ≫ (b ≫ a) = G.π.app k ≫ 𝟙 _ := by
    rw [← Category.assoc, K, Category.assoc, H, e.inv_hom_id_assoc, Category.comp_id]
  obtain ⟨l, g, eA⟩ := exists_actualBaseChangedOverlapMap_refine_eq D t p p
    c q hq hc (a ≫ b) (𝟙 _) hab (Category.id_comp _) HA
  obtain ⟨l', g', eB⟩ := exists_actualBaseChangedOverlapMap_refine_eq D t r r
    c q hq hc (b ≫ a) (𝟙 _) hba (Category.id_comp _) HB
  rw [actualBaseChangedOverlapMap_refine_id] at eA eB
  obtain ⟨m, f, f', hff⟩ := IsCofiltered.cospan g g'
  let w := f ≫ g
  let eM : pullback (t.app m) p ≅ pullback (t.app m) r := {
    hom := actualBaseChangedOverlapMap_refine D t p r w a ha
    inv := actualBaseChangedOverlapMap_refine D t r p w b hb
    hom_inv_id := by
      rw [← actualBaseChangedOverlapMap_refine_comp D t p r w p a b ha hb]
      exact actualBaseChangedOverlapMap_refine_preserves_id D t p f g (a ≫ b) hab eA
    inv_hom_id := by
      rw [← actualBaseChangedOverlapMap_refine_comp D t r p w r b a hb ha]
      change actualBaseChangedOverlapMap_refine D t r r (f ≫ g) (b ≫ a) hba = 𝟙 _
      rw [hff]
      exact actualBaseChangedOverlapMap_refine_preserves_id D t r f' g' (b ≫ a) hba eB }
  exact ⟨m, eM, actualBaseChangedOverlapMap_refine_fst D t p r w a ha,
    actualBaseChangedOverlapMap_refine_comparison D t p r c q hq w a ha e.hom he H⟩

end WP.AlgebraicGeometry.MarkedCurves
