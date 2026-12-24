import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteBaseChangedOverlapIsos
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteStageDisjointSections
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteAffineTransitionDescent

/-! An actual marked isomorphism between scalar extensions descends
along the affine transition limit, with every ordered mark. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

private theorem scalarSection_comp_projection {S T U X : Scheme.{0}}
    (s : T ⟶ S) (t : U ⟶ S) (u : T ⟶ U) (p : X ⟶ S)
    (a : S ⟶ X) (ha : a ≫ p = 𝟙 _)
    (v : pullback s p ⟶ pullback t p)
    (hf : v ≫ pullback.fst t p = pullback.fst s p ≫ u)
    (hg : v ≫ pullback.snd t p = pullback.snd s p) (hu : u ≫ t = s) :
    actualScalarSection s p a ha ≫ v = u ≫ actualScalarSection t p a ha := by
  apply pullback.hom_ext
  · simp only [Category.assoc, hf, actualScalarSection_fst_assoc, actualScalarSection_fst,
      Category.comp_id]
  · simp only [Category.assoc, hg, actualScalarSection_snd, reassoc_of% hu]

variable {I : Type} [Category.{0} I] [IsCofiltered I] {S A B : Scheme.{0}}
  (D : I ⥤ Scheme.{0}) (t : D ⟶ (Functor.const I).obj S)
  (p : A ⟶ S) (r : B ⟶ S)
  (c : Cone D) (q : c.pt ⟶ S) (hq : ∀ i, c.π.app i ≫ t.app i = q)

include hq in
/-- The isomorphism and the finitely many literal ordered section
identities both descend to a common stage. -/
theorem exists_actualMarkedIso_at_affineTransitionStage
    [∀ {i j : I} (u : i ⟶ j), IsAffineHom (D.map u)]
    [∀ i : I, CompactSpace ↥(D.obj i)] [∀ i : I, QuasiSeparatedSpace ↥(D.obj i)]
    [QuasiCompact p] [QuasiSeparated p] [LocallyOfFinitePresentation p]
    [QuasiCompact r] [QuasiSeparated r] [LocallyOfFinitePresentation r] (hc : IsLimit c)
    {J : Type} [Finite J] (a : J → (S ⟶ A)) (ha : ∀ j, a j ≫ p = 𝟙 _)
    (b : J → (S ⟶ B)) (hb : ∀ j, b j ≫ r = 𝟙 _)
    (e : pullback q p ≅ pullback q r) (he : e.hom ≫ pullback.fst q r = pullback.fst q p)
    (hMarks : ∀ j, actualScalarSection q p (a j) (ha j) ≫ e.hom =
      actualScalarSection q r (b j) (hb j)) :
    ∃ (i : I) (f : pullback (t.app i) p ≅ pullback (t.app i) r),
      f.hom ≫ pullback.fst (t.app i) r = pullback.fst (t.app i) p ∧
      ∀ j, actualScalarSection (t.app i) p (a j) (ha j) ≫ f.hom =
        actualScalarSection (t.app i) r (b j) (hb j) := by
  obtain ⟨i, f, hf, hComp⟩ := exists_actualBaseChangedOverlapIso_at_finiteStage
    D t p r c q hq hc e he
  let C (X : Scheme.{0}) (k : X ⟶ S) := actualBaseChangedAffineTransitionCone D t k c q hq
  let aᵢ (j : J) := actualScalarSection (t.app i) p (a j) (ha j)
  let bᵢ (j : J) := actualScalarSection (t.app i) r (b j) (hb j)
  have ca (j : J) : actualScalarSection q p (a j) (ha j) ≫ (C A p).π.app i = c.π.app i ≫ aᵢ j :=
    scalarSection_comp_projection q (t.app i) (c.π.app i) p (a j) (ha j) _
      (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) (hq i)
  have cb (j : J) : actualScalarSection q r (b j) (hb j) ≫ (C B r).π.app i = c.π.app i ≫ bᵢ j :=
    scalarSection_comp_projection q (t.app i) (c.π.app i) r (b j) (hb j) _
      (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) (hq i)
  have hBaseMarks (j : J) : c.π.app i ≫ aᵢ j ≫ f.hom = c.π.app i ≫ bᵢ j := by
    rw [← Category.assoc, ← ca, Category.assoc, hComp, ← Category.assoc, hMarks, cb]
  let m (j : J) := aᵢ j ≫ f.hom ≫ pullback.snd (t.app i) r
  let n (j : J) := bᵢ j ≫ pullback.snd (t.app i) r
  have hm (j : J) : t.app i = m j ≫ r := by
    simp only [m, Category.assoc, ← pullback.condition, reassoc_of% hf, aᵢ,
      actualScalarSection_fst_assoc]
  have hn (j : J) : t.app i = n j ≫ r := by
    simp only [n, Category.assoc, ← pullback.condition, bᵢ,
      actualScalarSection_fst_assoc]
  have H (j : J) : c.π.app i ≫ m j = c.π.app i ≫ n j := by
    change c.π.app i ≫ (aᵢ j ≫ f.hom ≫ pullback.snd (t.app i) r) =
      c.π.app i ≫ bᵢ j ≫ pullback.snd (t.app i) r
    simpa only [Category.assoc] using
      congrArg (fun f ↦ f ≫ pullback.snd (t.app i) r) (hBaseMarks j)
  have _ (_ : J) : LocallyOfFiniteType r := inferInstance
  obtain ⟨k, u, hU⟩ := exists_finiteMorphismEqualities_descend_on_affineTransitionLimit
    (fun _ : J ↦ D) (fun _ ↦ t) (fun _ ↦ c) (fun _ ↦ hc) i (fun _ ↦ B) (fun _ ↦ r)
    m n hm hn H
  let f' := actualBaseChangedOverlapIso_refine D t p r u f hf
  have hu : D.map u ≫ t.app i = t.app k := by
    simpa only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id] using t.naturality u
  have hs (j : J) : actualScalarSection (t.app k) p (a j) (ha j) ≫
      (actualBaseChangedAffineTransitionDiagram D t p).map u = D.map u ≫ aᵢ j :=
    scalarSection_comp_projection (t.app k) (t.app i) (D.map u) p (a j) (ha j) _
      (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) hu
  refine ⟨k, f', actualBaseChangedOverlapMap_refine_fst D t p r u f.hom hf, fun j ↦ ?_⟩
  apply pullback.hom_ext
  · change (actualScalarSection (t.app k) p (a j) (ha j) ≫
      actualBaseChangedOverlapMap_refine D t p r u f.hom hf) ≫ pullback.fst (t.app k) r = _
    rw [Category.assoc, actualBaseChangedOverlapMap_refine_fst, actualScalarSection_fst,
      actualScalarSection_fst]
  · change (actualScalarSection (t.app k) p (a j) (ha j) ≫
      actualBaseChangedOverlapMap_refine D t p r u f.hom hf) ≫ pullback.snd (t.app k) r = _
    rw [Category.assoc, actualBaseChangedOverlapMap_refine_snd, ← Category.assoc, hs,
      Category.assoc, actualScalarSection_snd]
    have h := hU j
    change D.map u ≫ m j = D.map u ≫ n j at h
    rw [h]
    simp only [n, bᵢ, actualScalarSection_snd, reassoc_of% hu]

end WP.AlgebraicGeometry.MarkedCurves
