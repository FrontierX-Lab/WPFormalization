import Papers.WP.Proof.AlgebraicGeometry.ActualEtaleChartRefinement
import Papers.WP.Proof.AlgebraicGeometry.ActualBaseChangedOverlapMapEqualityDescent

/-! The descent of an original étale map between actual chosen models
can be taken to be étale at a finite coefficient stage. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

private theorem etale_cartesianChartMap_iff {P X W Y S T : Scheme.{0}}
    (f : P ⟶ X) (b : P ⟶ W) (a : W ⟶ Y) (v : X ⟶ Y) (p : Y ⟶ S)
    (s : T ⟶ S) (e : X ≅ pullback s p) (hp : e.hom ≫ pullback.snd s p = v)
    (H : IsPullback f b v a) :
    Etale f ↔ Etale (actualCartesianChartMap p a s) := by
  let C := actualCartesianChartMap_isPullback p a s
  have H' : IsPullback (f ≫ e.hom) b (pullback.snd s p) a :=
    H.of_iso (Iso.refl _) e (Iso.refl _) (Iso.refl _)
      (by simp) (by simp) (by simp [hp]) (by simp)
  let M := H'.isoPullback ≪≫ C.isoPullback.symm
  have hM : M.hom ≫ actualCartesianChartMap p a s = f ≫ e.hom := by
    change (H'.isoPullback.hom ≫ C.isoPullback.inv) ≫ actualCartesianChartMap p a s =
      f ≫ e.hom
    have hInv : C.isoPullback.inv ≫ actualCartesianChartMap p a s = pullback.fst _ _ :=
      (congrArg (C.isoPullback.inv ≫ ·) C.isoPullback_hom_fst.symm).trans
        (Iso.inv_hom_id_assoc C.isoPullback _)
    rw [Category.assoc, hInv, H'.isoPullback_hom_fst]
  exact (MorphismProperty.cancel_right_of_respectsIso @Etale f e.hom).symm.trans
    ((Iff.of_eq (congrArg Etale hM.symm)).trans
      (MorphismProperty.cancel_left_of_respectsIso @Etale M.hom _))

variable {I : Type} [Category.{0} I] {S Y Z : Scheme.{0}}
  (D : I ⥤ Scheme.{0}) (t : D ⟶ (Functor.const I).obj S)
  (p : Y ⟶ S) (r : Z ⟶ S)

private abbrev A := actualBaseChangedAffineTransitionDiagram D t r
private abbrev B := actualBaseChangedAffineTransitionDiagram D t p

variable (c : Cone D) (q : c.pt ⟶ S) (hq : ∀ i, c.π.app i ≫ t.app i = q)

private abbrev L := actualBaseChangedAffineTransitionCone D t r c q hq
private abbrev M := actualBaseChangedAffineTransitionCone D t p c q hq

/-- The exact limit comparison of an original map with a finite-stage
overlap map is a Cartesian chart square. -/
theorem actualBaseChangedOverlapMap_limit_isPullback {i : I}
    (a : (A D t r).obj i ⟶ (B D t p).obj i)
    (ha : a ≫ pullback.fst (t.app i) p = pullback.fst (t.app i) r)
    (f : pullback q r ⟶ pullback q p) (hf : f ≫ pullback.fst q p = pullback.fst q r)
    (H : (L D t r c q hq).π.app i ≫ a = f ≫ (M D t p c q hq).π.app i) :
    IsPullback f ((L D t r c q hq).π.app i) ((M D t p c q hq).π.app i) a := by
  have P := (actualBaseChangedAffineTransitionCone_π_isPullback D t r c q hq i).flip
  rw [← hf, ← ha] at P
  exact P.of_right H.symm
    (actualBaseChangedAffineTransitionCone_π_isPullback D t p c q hq i).flip

omit c q hq in
/-- The finite refinement of an actual stage map is its Cartesian chart
extension along the corresponding target transition. -/
theorem actualBaseChangedOverlapMap_refine_isPullback {i j : I} (u : j ⟶ i)
    (a : (A D t r).obj i ⟶ (B D t p).obj i)
    (ha : a ≫ pullback.fst (t.app i) p = pullback.fst (t.app i) r) :
    IsPullback (actualBaseChangedOverlapMap_refine D t r p u a ha)
      ((A D t r).map u) ((B D t p).map u) a := by
  have P := (actualBaseChangedAffineTransitionDiagram_map_isPullback D t r u).flip
  rw [← actualBaseChangedOverlapMap_refine_fst D t r p u a ha, ← ha] at P
  exact P.of_right (actualBaseChangedOverlapMap_refine_naturality D t r p u a ha)
    (actualBaseChangedAffineTransitionDiagram_map_isPullback D t p u).flip

variable [IsCofiltered I]

set_option maxHeartbeats 1600000 in
-- Étaleness is checked on the same morphism via the two exact Cartesian grid comparisons.
/-- The original étale map descends to a genuine étale finite-stage map
between the chosen finitely presented source and target models. -/
theorem exists_actualBaseChangedEtaleOverlapMap_at_finiteStage
    [∀ i, IsAffine (D.obj i)] [∀ i, IsLocallyNoetherian (D.obj i)]
    [∀ {i j : I} (u : i ⟶ j), IsAffineHom (D.map u)]
    [QuasiCompact r] [QuasiSeparated r] [LocallyOfFinitePresentation r] [LocallyOfFinitePresentation p]
    (hc : IsLimit c)
    (f : pullback q r ⟶ pullback q p) (hf : f ≫ pullback.fst q p = pullback.fst q r) [Etale f] :
    ∃ (j : I) (a : (A D t r).obj j ⟶ (B D t p).obj j),
      Etale a ∧ a ≫ pullback.fst (t.app j) p = pullback.fst (t.app j) r ∧
      (L D t r c q hq).π.app j ≫ a = f ≫ (M D t p c q hq).π.app j := by
  have _ (i : I) : CompactSpace ↥(D.obj i) := inferInstance
  have _ (i : I) : QuasiSeparatedSpace ↥(D.obj i) := inferInstance
  obtain ⟨i, a, ha, H⟩ := exists_actualBaseChangedOverlapMap_at_finiteStage
    D t r p c q hq hc f hf
  let p' := pullback.fst (t.app i) p
  let D' := Over.forget i ⋙ D
  let t' : D' ⟶ (Functor.const (Over i)).obj (D.obj i) := {
    app a := D.map a.hom
    naturality a b w := by
      change D.map w.left ≫ D.map b.hom = D.map a.hom ≫ 𝟙 _
      rw [← D.map_comp, Over.w, Category.comp_id] }
  let c' := c.whisker (Over.forget i)
  let q' := c.π.app i
  have hc' : IsLimit c' := (Functor.Initial.isLimitWhiskerEquiv (Over.forget i) c).symm hc
  have hq' (j : Over i) : c'.π.app j ≫ t'.app j = q' := c.w j.hom
  have _ (j : Over i) : IsAffine (D'.obj j) := inferInstanceAs (IsAffine (D.obj j.left))
  have _ (j : Over i) : IsLocallyNoetherian (D'.obj j) :=
    inferInstanceAs (IsLocallyNoetherian (D.obj j.left))
  have _ {j k : Over i} (u : j ⟶ k) : IsAffineHom (D'.map u) :=
    inferInstanceAs (IsAffineHom (D.map u.left))
  let P := (actualBaseChangedAffineTransitionCone_π_isPullback D t p c q hq i).flip
  have hEt : Etale (actualCartesianChartMap p' a q') :=
    (etale_cartesianChartMap_iff f ((L D t r c q hq).π.app i) a
      ((M D t p c q hq).π.app i) p' q' P.isoPullback P.isoPullback_hom_snd
      (actualBaseChangedOverlapMap_limit_isPullback D t p r c q hq a ha f hf H)).mp inferInstance
  let _ : IsAffine (D.obj i) := inferInstance
  let _ : LocallyOfFinitePresentation p' := MorphismProperty.pullback_fst _ _ inferInstance
  let _ : IsLocallyNoetherian ((B D t p).obj i) := LocallyOfFiniteType.isLocallyNoetherian p'
  let _ : LocallyOfFiniteType (a ≫ p') := ha.symm ▸
    (MorphismProperty.pullback_fst _ _ (inferInstance : LocallyOfFiniteType r))
  let _ : LocallyOfFiniteType a := locallyOfFiniteType_of_comp a p'
  let _ : LocallyOfFinitePresentation a := inferInstance
  let _ : CompactSpace ↥((A D t r).obj i) := QuasiCompact.compactSpace_of_compactSpace
    (pullback.fst (t.app i) r)
  let _ : Etale (actualCartesianChartMap p' a q') := hEt
  obtain ⟨j, hj⟩ := exists_actualCartesianEtaleChartRefinement p' a D' t' c' q' hq' hc'
  let u : j.left ⟶ i := j.hom
  let a' := actualBaseChangedOverlapMap_refine D t r p u a ha
  let K := (actualBaseChangedAffineTransitionDiagram_map_isPullback D t p u).flip
  have hA' : Etale a' :=
    (etale_cartesianChartMap_iff a' ((A D t r).map u) a ((B D t p).map u) p'
      (D.map u) K.isoPullback K.isoPullback_hom_snd
      (actualBaseChangedOverlapMap_refine_isPullback D t p r u a ha)).mpr hj
  exact ⟨j.left, a', hA', actualBaseChangedOverlapMap_refine_fst D t r p u a ha,
    actualBaseChangedOverlapMap_refine_comparison D t r p c q hq u a ha f hf H⟩

end WP.AlgebraicGeometry.MarkedCurves
