import Papers.WP.Proof.AlgebraicGeometry.ActualBaseChangedAffineTransitionLimit

/-! An actual map between two Cartesian overlap charts descends with
its base equation to a single finite stage. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {I : Type} [Category.{0} I] [IsCofiltered I] {S A B : Scheme.{0}}
  (D : I ⥤ Scheme.{0}) (t : D ⟶ (Functor.const I).obj S)
  (p : A ⟶ S) (r : B ⟶ S)
  (c : Cone D) (q : c.pt ⟶ S) (hq : ∀ i, c.π.app i ≫ t.app i = q)

private abbrev P := actualBaseChangedAffineTransitionDiagram D t p
private abbrev C := actualBaseChangedAffineTransitionCone D t p c q hq

/-- A morphism between genuine base-changed charts descends to an actual
morphism over the same later-stage base, with the literal comparison square. -/
theorem exists_actualBaseChangedOverlapMap_at_finiteStage
    [∀ {i j : I} (u : i ⟶ j), IsAffineHom (D.map u)]
    [∀ i : I, CompactSpace ↥(D.obj i)] [∀ i : I, QuasiSeparatedSpace (D.obj i)]
    [QuasiCompact p] [QuasiSeparated p] [LocallyOfFinitePresentation r] (hc : IsLimit c)
    (a : pullback q p ⟶ pullback q r)
    (ha : a ≫ pullback.fst q r = pullback.fst q p) :
    ∃ (i : I) (b : pullback (t.app i) p ⟶ pullback (t.app i) r),
      b ≫ pullback.fst (t.app i) r = pullback.fst (t.app i) p ∧
        (C D t p c q hq).π.app i ≫ b = a ≫ (C D t r c q hq).π.app i := by
  let F := C D t p c q hq
  let G := C D t r c q hq
  let T : P D t p ⟶ (Functor.const I).obj S :=
    actualBaseChangedAffineTransitionDiagram_fst D t p ≫ t
  let m := a ≫ pullback.snd q r
  let _ (i : I) : CompactSpace ↥((P D t p).obj i) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.fst (t.app i) p)
  let _ (i : I) : QuasiSeparatedSpace ((P D t p).obj i) :=
    quasiSeparatedSpace_of_quasiSeparated (pullback.fst (t.app i) p)
  have h : F.π ≫ T = (Functor.const I).map (m ≫ r) := by
    ext i
    change F.π.app i ≫ pullback.fst (t.app i) p ≫ t.app i =
      (a ≫ pullback.snd q r) ≫ r
    rw [← Category.assoc, show F.π.app i ≫ pullback.fst (t.app i) p =
      pullback.fst q p ≫ c.π.app i from pullback.lift_fst _ _ _]
    rw [Category.assoc, hq i, Category.assoc, ← pullback.condition, ← Category.assoc, ha]
  obtain ⟨i, b, hb, hbOver⟩ :=
    Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation (P D t p) T r F
      (actualBaseChangedAffineTransitionCone_isLimit D t p c q hq hc) m h
  have hh : pullback.fst (t.app i) p ≫ t.app i = b ≫ r := hbOver.symm
  let e := pullback.lift (pullback.fst (t.app i) p) b hh
  refine ⟨i, e, pullback.lift_fst _ _ _, ?_⟩
  apply pullback.hom_ext
  · change (F.π.app i ≫ e) ≫ pullback.fst (t.app i) r =
      (a ≫ G.π.app i) ≫ pullback.fst (t.app i) r
    simp only [Category.assoc, e, pullback.lift_fst]
    rw [show F.π.app i ≫ pullback.fst (t.app i) p =
      pullback.fst q p ≫ c.π.app i from pullback.lift_fst _ _ _,
      show G.π.app i ≫ pullback.fst (t.app i) r =
      pullback.fst q r ≫ c.π.app i from pullback.lift_fst _ _ _, ← Category.assoc, ha]
  · change (F.π.app i ≫ e) ≫ pullback.snd (t.app i) r =
      (a ≫ G.π.app i) ≫ pullback.snd (t.app i) r
    rw [Category.assoc, Category.assoc, show e ≫ pullback.snd (t.app i) r = b from
      pullback.lift_snd _ _ _, show G.π.app i ≫ pullback.snd (t.app i) r =
        pullback.snd q r from pullback.lift_snd _ _ _, hb]

end WP.AlgebraicGeometry.MarkedCurves
