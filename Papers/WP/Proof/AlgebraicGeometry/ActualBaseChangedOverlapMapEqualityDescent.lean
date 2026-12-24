import Papers.WP.Proof.AlgebraicGeometry.ActualBaseChangedOverlapMapRefinement

/-! The Cartesian refinements preserve composition and detect actual
overlap equalities over a sufficiently large finite coefficient base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {I : Type} [Category.{0} I] {S A B E : Scheme.{0}}
  (D : I ⥤ Scheme.{0}) (t : D ⟶ (Functor.const I).obj S)
  (p : A ⟶ S) (r : B ⟶ S)

private abbrev P := actualBaseChangedAffineTransitionDiagram D t p
private abbrev C := actualBaseChangedAffineTransitionCone D t p

/-- Refinement preserves the identity of the actual scalar extension. -/
theorem actualBaseChangedOverlapMap_refine_id {i j : I} (v : j ⟶ i) :
    actualBaseChangedOverlapMap_refine D t p p v (𝟙 _) (Category.id_comp _) = 𝟙 _ := by
  apply pullback.hom_ext
  · rw [actualBaseChangedOverlapMap_refine_fst, Category.id_comp]
  · simp only [actualBaseChangedOverlapMap_refine_snd, Category.id_comp]
    exact pullback.lift_snd _ _ _

/-- Refinement preserves actual composition over the finite-stage base. -/
theorem actualBaseChangedOverlapMap_refine_comp {i j : I} (v : j ⟶ i) (l : E ⟶ S)
    (a : pullback (t.app i) p ⟶ pullback (t.app i) r)
    (b : pullback (t.app i) r ⟶ pullback (t.app i) l)
    (ha : a ≫ pullback.fst (t.app i) r = pullback.fst (t.app i) p)
    (hb : b ≫ pullback.fst (t.app i) l = pullback.fst (t.app i) r) :
    actualBaseChangedOverlapMap_refine D t p l v (a ≫ b)
      (by rw [Category.assoc, hb, ha]) =
      actualBaseChangedOverlapMap_refine D t p r v a ha ≫
        actualBaseChangedOverlapMap_refine D t r l v b hb := by
  have h : (a ≫ b) ≫ pullback.fst (t.app i) l = pullback.fst (t.app i) p := by
    rw [Category.assoc, hb, ha]
  let c := actualBaseChangedOverlapMap_refine D t p l v (a ≫ b) h
  let a' := actualBaseChangedOverlapMap_refine D t p r v a ha
  let b' := actualBaseChangedOverlapMap_refine D t r l v b hb
  change c = a' ≫ b'
  have hc₁ : c ≫ pullback.fst (t.app j) l = pullback.fst (t.app j) p :=
    actualBaseChangedOverlapMap_refine_fst D t p l v (a ≫ b) h
  have hc₂ : c ≫ pullback.snd (t.app j) l = (P D t p).map v ≫ (a ≫ b) ≫
      pullback.snd (t.app i) l :=
    actualBaseChangedOverlapMap_refine_snd D t p l v (a ≫ b) h
  apply pullback.hom_ext
  · rw [hc₁, Category.assoc]
    change pullback.fst (t.app j) p = actualBaseChangedOverlapMap_refine D t p r v a ha ≫
      actualBaseChangedOverlapMap_refine D t r l v b hb ≫ pullback.fst (t.app j) l
    rw [actualBaseChangedOverlapMap_refine_fst, actualBaseChangedOverlapMap_refine_fst]
  · rw [hc₂, Category.assoc]
    change (P D t p).map v ≫ (a ≫ b) ≫ pullback.snd (t.app i) l =
      actualBaseChangedOverlapMap_refine D t p r v a ha ≫
        actualBaseChangedOverlapMap_refine D t r l v b hb ≫ pullback.snd (t.app j) l
    rw [actualBaseChangedOverlapMap_refine_snd, actualBaseChangedOverlapMap_refine_naturality_assoc,
      Category.assoc a b]

section Limit

variable [IsCofiltered I] (c : Cone D) (q : c.pt ⟶ S) (hq : ∀ i, c.π.app i ≫ t.app i = q)

omit [IsCofiltered I] in
/-- Refining a morphism preserves its actual comparison with the original
scalar extension. -/
theorem actualBaseChangedOverlapMap_refine_comparison {i j : I} (v : j ⟶ i)
    (a : pullback (t.app i) p ⟶ pullback (t.app i) r)
    (ha : a ≫ pullback.fst (t.app i) r = pullback.fst (t.app i) p)
    (b : pullback q p ⟶ pullback q r)
    (hb : b ≫ pullback.fst q r = pullback.fst q p)
    (H : (C D t p c q hq).π.app i ≫ a = b ≫ (C D t r c q hq).π.app i) :
    (C D t p c q hq).π.app j ≫ actualBaseChangedOverlapMap_refine D t p r v a ha =
      b ≫ (C D t r c q hq).π.app j := by
  let F := C D t p c q hq
  let G := C D t r c q hq
  apply pullback.hom_ext
  · change (F.π.app j ≫ _) ≫ pullback.fst (t.app j) r =
      (b ≫ G.π.app j) ≫ pullback.fst (t.app j) r
    rw [Category.assoc, Category.assoc, actualBaseChangedOverlapMap_refine_fst]
    rw [show F.π.app j ≫ pullback.fst (t.app j) p = pullback.fst q p ≫ c.π.app j from
      pullback.lift_fst _ _ _, show G.π.app j ≫ pullback.fst (t.app j) r =
        pullback.fst q r ≫ c.π.app j from pullback.lift_fst _ _ _, ← Category.assoc, hb]
  · change (F.π.app j ≫ _) ≫ pullback.snd (t.app j) r =
      (b ≫ G.π.app j) ≫ pullback.snd (t.app j) r
    rw [Category.assoc, Category.assoc, actualBaseChangedOverlapMap_refine_snd]
    rw [← Category.assoc (F.π.app j), F.w v,
      ← Category.assoc (F.π.app i), H, Category.assoc]
    rw [show G.π.app i ≫ pullback.snd (t.app i) r = pullback.snd q r from
      pullback.lift_snd _ _ _, show G.π.app j ≫ pullback.snd (t.app j) r =
        pullback.snd q r from pullback.lift_snd _ _ _]

/-- If two same-stage overlap maps agree on the actual limit, their Cartesian
refinements already agree at an appropriate finite stage. -/
theorem exists_actualBaseChangedOverlapMap_refine_eq
    [∀ {i j : I} (u : i ⟶ j), IsAffineHom (D.map u)]
    [∀ i : I, CompactSpace ↥(D.obj i)]
    [QuasiCompact p] [LocallyOfFiniteType r] (hc : IsLimit c)
    {i : I} (a b : pullback (t.app i) p ⟶ pullback (t.app i) r)
    (ha : a ≫ pullback.fst (t.app i) r = pullback.fst (t.app i) p)
    (hb : b ≫ pullback.fst (t.app i) r = pullback.fst (t.app i) p)
    (H : (C D t p c q hq).π.app i ≫ a = (C D t p c q hq).π.app i ≫ b) :
    ∃ (j : I) (v : j ⟶ i),
      actualBaseChangedOverlapMap_refine D t p r v a ha =
        actualBaseChangedOverlapMap_refine D t p r v b hb := by
  let F := C D t p c q hq
  let T : P D t p ⟶ (Functor.const I).obj S :=
    actualBaseChangedAffineTransitionDiagram_fst D t p ≫ t
  let _ (i : I) : CompactSpace ↥((P D t p).obj i) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.fst (t.app i) p)
  have hOver (v : pullback (t.app i) p ⟶ pullback (t.app i) r)
      (hv : v ≫ pullback.fst (t.app i) r = pullback.fst (t.app i) p) :
      T.app i = (v ≫ pullback.snd (t.app i) r) ≫ r := by
    change pullback.fst (t.app i) p ≫ t.app i = _
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, hv]
  obtain ⟨j, v, h⟩ := Scheme.exists_hom_comp_eq_comp_of_locallyOfFiniteType
    (P D t p) T r F (actualBaseChangedAffineTransitionCone_isLimit D t p c q hq hc)
    (a ≫ pullback.snd (t.app i) r) (b ≫ pullback.snd (t.app i) r)
    (hOver a ha) (hOver b hb)
    (by rw [← Category.assoc, ← Category.assoc, H])
  refine ⟨j, v, ?_⟩
  apply pullback.hom_ext
  · rw [actualBaseChangedOverlapMap_refine_fst, actualBaseChangedOverlapMap_refine_fst]
  · rw [actualBaseChangedOverlapMap_refine_snd, actualBaseChangedOverlapMap_refine_snd]
    exact h

end Limit

end WP.AlgebraicGeometry.MarkedCurves
