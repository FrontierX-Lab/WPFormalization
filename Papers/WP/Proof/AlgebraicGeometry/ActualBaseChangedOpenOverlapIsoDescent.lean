import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteBaseChangedOverlapIsos
import Papers.WP.Proof.AlgebraicGeometry.ActualBaseChangedOverlapOpen

/-! The actual isomorphism between two open overlaps gives an isomorphism
of their finite-stage open refinements, retaining the original transition. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {I : Type} [Category.{0} I] {S A B : Scheme.{0}}
  (D : I ⥤ Scheme.{0}) (t : D ⟶ (Functor.const I).obj S) (p : A ⟶ S)
  (c : Cone D) (q : c.pt ⟶ S) (hq : ∀ i, c.π.app i ≫ t.app i = q)

private abbrev P := actualBaseChangedAffineTransitionDiagram D t p
private abbrev C := actualBaseChangedAffineTransitionCone D t p c q hq

/-- The original comparison of an open overlap with its later-stage model. -/
def actualBaseChangedOpenOverlap_refinementMap {i j : I} (u : j ⟶ i)
    (W : (pullback (t.app i) p).Opens) :
    (((C D t p c q hq).π.app i) ⁻¹ᵁ W).toScheme ⟶ (((P D t p).map u) ⁻¹ᵁ W).toScheme :=
  ((C D t p c q hq).π.app j).resLE _ _
    (by rw [← Scheme.Hom.comp_preimage, (C D t p c q hq).w])

private abbrev stages (i : I) := Over.forget i ⋙ D

private def stages_ground (i : I) : stages D i ⟶ (Functor.const (Over i)).obj (D.obj i) where
  app j := D.map j.hom
  naturality := by
    intro j k f
    change D.map f.left ≫ D.map k.hom = D.map j.hom ≫ 𝟙 _
    rw [← Functor.map_comp, Over.w, Category.comp_id]

private theorem stages_cone_base (i : I) (j : Over i) :
    (c.whisker (Over.forget i)).π.app j ≫ (stages_ground D i).app j = c.π.app i :=
  c.w j.hom

private abbrev WDiagram (i : I) {Y : Scheme.{0}} (r : Y ⟶ D.obj i) :=
  actualBaseChangedAffineTransitionDiagram (stages D i) (stages_ground D i) r

private abbrev WCone (i : I) {Y : Scheme.{0}} (r : Y ⟶ D.obj i) :=
  actualBaseChangedAffineTransitionCone (stages D i) (stages_ground D i) r
    (c.whisker (Over.forget i))
    (c.π.app i) (stages_cone_base D c i)

private theorem openOverlap_refinementMap_comparison {i j : I} (u : j ⟶ i)
    (W : (pullback (t.app i) p).Opens) :
    let L := actualBaseChangedOverlapOpen_limit_isPullback D t p c q hq i W
    let R := actualBaseChangedOverlapOpen_refinement_isPullback D t p u W
    L.isoPullback.hom ≫
      (WCone D c i (W.ι ≫ pullback.fst (t.app i) p)).π.app (Over.mk u) =
        actualBaseChangedOpenOverlap_refinementMap D t p c q hq u W ≫ R.isoPullback.hom := by
  let L := actualBaseChangedOverlapOpen_limit_isPullback D t p c q hq i W
  let R := actualBaseChangedOverlapOpen_refinement_isPullback D t p u W
  let f := (C D t p c q hq).π.app i
  let g := (C D t p c q hq).π.app j
  let h := (P D t p).map u
  let W₀ := f ⁻¹ᵁ W
  let W₁ := h ⁻¹ᵁ W
  let a := actualBaseChangedOpenOverlap_refinementMap D t p c q hq u W
  let C' := WCone D c i (W.ι ≫ pullback.fst (t.app i) p)
  have ha : a ≫ W₁.ι = W₀.ι ≫ g := g.resLE_comp_ι _
  change L.isoPullback.hom ≫ C'.π.app (Over.mk u) = a ≫ R.isoPullback.hom
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc]
    have h₀ : C'.π.app (Over.mk u) ≫ pullback.fst _ _ =
        pullback.fst (c.π.app i) (W.ι ≫ pullback.fst (t.app i) p) ≫ c.π.app j :=
      pullback.lift_fst _ _ _
    have h₁ : R.isoPullback.hom ≫ pullback.fst ((stages_ground D i).app (Over.mk u))
        (W.ι ≫ pullback.fst (t.app i) p) = W₁.ι ≫ pullback.fst (t.app j) p :=
      R.isoPullback_hom_fst
    rw [h₀, L.isoPullback_hom_fst_assoc, h₁, ← Category.assoc a, ha]
    simp only [Category.assoc]
    exact congrArg (W₀.ι ≫ ·) (pullback.lift_fst _ _ _).symm
  · rw [Category.assoc, Category.assoc]
    have h₀ : C'.π.app (Over.mk u) ≫ pullback.snd _ _ =
        pullback.snd (c.π.app i) (W.ι ≫ pullback.fst (t.app i) p) :=
      pullback.lift_snd _ _ _
    have h₁ : R.isoPullback.hom ≫ pullback.snd ((stages_ground D i).app (Over.mk u))
        (W.ι ≫ pullback.fst (t.app i) p) = h ∣_ W :=
      R.isoPullback_hom_snd
    rw [h₀, L.isoPullback_hom_snd, h₁]
    apply (cancel_mono W.ι).mp
    change (f ∣_ W) ≫ W.ι = (a ≫ h ∣_ W) ≫ W.ι
    rw [morphismRestrict_ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, ha,
      Category.assoc, show g ≫ h = f from (C D t p c q hq).w u]

variable [IsCofiltered I]

/-- A finite family of isomorphisms of original open overlaps descends to
literal open refinements at one common finite stage. -/
theorem exists_finiteActualBaseChangedOpenOverlapIsos_at_finiteStage
    [∀ {i j : I} (v : i ⟶ j), IsAffineHom (D.map v)]
    [∀ i : I, CompactSpace ↥(D.obj i)] [∀ i : I, QuasiSeparatedSpace (D.obj i)]
    (hc : IsLimit c) (i : I) {J : Type} [Finite J] {A₀ B₀ : J → Scheme.{0}}
    (pA : ∀ k, A₀ k ⟶ S) (pB : ∀ k, B₀ k ⟶ S)
    (W : ∀ k, (pullback (t.app i) (pA k)).Opens)
    (V : ∀ k, (pullback (t.app i) (pB k)).Opens)
    [∀ k, QuasiCompact ((W k).ι ≫ pullback.fst (t.app i) (pA k))]
    [∀ k, QuasiSeparated ((W k).ι ≫ pullback.fst (t.app i) (pA k))]
    [∀ k, LocallyOfFinitePresentation ((W k).ι ≫ pullback.fst (t.app i) (pA k))]
    [∀ k, QuasiCompact ((V k).ι ≫ pullback.fst (t.app i) (pB k))]
    [∀ k, QuasiSeparated ((V k).ι ≫ pullback.fst (t.app i) (pB k))]
    [∀ k, LocallyOfFinitePresentation ((V k).ι ≫ pullback.fst (t.app i) (pB k))]
    (e : ∀ k, (((C D t (pA k) c q hq).π.app i) ⁻¹ᵁ W k).toScheme ≅
      (((C D t (pB k) c q hq).π.app i) ⁻¹ᵁ V k).toScheme)
    (he : ∀ k, (e k).hom ≫ (((C D t (pB k) c q hq).π.app i) ⁻¹ᵁ V k).ι ≫
      pullback.fst q (pB k) = (((C D t (pA k) c q hq).π.app i) ⁻¹ᵁ W k).ι ≫
        pullback.fst q (pA k)) :
    ∃ (j : I) (u : j ⟶ i)
      (E : ∀ k, (((P D t (pA k)).map u) ⁻¹ᵁ W k).toScheme ≅
        (((P D t (pB k)).map u) ⁻¹ᵁ V k).toScheme),
      ∀ k, (E k).hom ≫ (((P D t (pB k)).map u) ⁻¹ᵁ V k).ι ≫ pullback.fst (t.app j) (pB k) =
        (((P D t (pA k)).map u) ⁻¹ᵁ W k).ι ≫ pullback.fst (t.app j) (pA k) ∧
      actualBaseChangedOpenOverlap_refinementMap D t (pA k) c q hq u (W k) ≫ (E k).hom =
        (e k).hom ≫ actualBaseChangedOpenOverlap_refinementMap D t (pB k) c q hq u (V k) := by
  let L (k : J) := actualBaseChangedOverlapOpen_limit_isPullback D t (pA k) c q hq i (W k)
  let M (k : J) := actualBaseChangedOverlapOpen_limit_isPullback D t (pB k) c q hq i (V k)
  let e' (k : J) := (L k).isoPullback.symm ≪≫ e k ≪≫ (M k).isoPullback
  let S' := stages D i
  let t' := stages_ground D i
  let c' := c.whisker (Over.forget i)
  let q' := c.π.app i
  let p' (k : J) := (W k).ι ≫ pullback.fst (t.app i) (pA k)
  let r' (k : J) := (V k).ι ≫ pullback.fst (t.app i) (pB k)
  have he' (k : J) : (e' k).hom ≫ pullback.fst q' (r' k) = pullback.fst q' (p' k) := by
    change (L k).isoPullback.inv ≫ (e k).hom ≫ (M k).isoPullback.hom ≫
      pullback.fst q' (r' k) = _
    rw [(M k).isoPullback_hom_fst, he, (L k).isoPullback_inv_fst]
  let h : IsLimit c' := ((Functor.Initial.isLimitWhiskerEquiv (Over.forget i) c).symm) hc
  have _ (j : Over i) : CompactSpace ↥(S'.obj j) := inferInstanceAs (CompactSpace ↥(D.obj j.left))
  have _ (j : Over i) : QuasiSeparatedSpace (S'.obj j) :=
    inferInstanceAs (QuasiSeparatedSpace (D.obj j.left))
  have _ {j k : Over i} (u : j ⟶ k) : IsAffineHom (S'.map u) :=
    inferInstanceAs (IsAffineHom (D.map u.left))
  obtain ⟨j, a, Ha⟩ := exists_finiteActualBaseChangedOverlapIsos_at_finiteStage
    S' t' c' q' (stages_cone_base D c i) h p' r' e' he'
  let L' (k : J) := actualBaseChangedOverlapOpen_refinement_isPullback D t (pA k) j.hom (W k)
  let M' (k : J) := actualBaseChangedOverlapOpen_refinement_isPullback D t (pB k) j.hom (V k)
  let E (k : J) := (L' k).isoPullback ≪≫ a k ≪≫ (M' k).isoPullback.symm
  refine ⟨j.left, j.hom, E, fun k ↦ ⟨?_, ?_⟩⟩
  · change (L' k).isoPullback.hom ≫ (a k).hom ≫ (M' k).isoPullback.inv ≫
      (((P D t (pB k)).map j.hom) ⁻¹ᵁ V k).ι ≫ pullback.fst (t.app j.left) (pB k) = _
    have hM' : (M' k).isoPullback.inv ≫ (((P D t (pB k)).map j.hom) ⁻¹ᵁ V k).ι ≫
        pullback.fst (t.app j.left) (pB k) = pullback.fst (t'.app j) (r' k) :=
      (M' k).isoPullback_inv_fst
    rw [hM', (Ha k).1]
    exact (L' k).isoPullback_hom_fst
  · apply (cancel_mono (M' k).isoPullback.hom).mp
    let u := actualBaseChangedOpenOverlap_refinementMap D t (pA k) c q hq j.hom (W k)
    let v := actualBaseChangedOpenOverlap_refinementMap D t (pB k) c q hq j.hom (V k)
    have hL : (L k).isoPullback.hom ≫ (WCone D c i (p' k)).π.app j =
        u ≫ (L' k).isoPullback.hom := by
      cases j
      exact openOverlap_refinementMap_comparison D t (pA k) c q hq _ (W k)
    have hM : (M k).isoPullback.hom ≫ (WCone D c i (r' k)).π.app j =
        v ≫ (M' k).isoPullback.hom := by
      cases j
      exact openOverlap_refinementMap_comparison D t (pB k) c q hq _ (V k)
    have hA : (WCone D c i (p' k)).π.app j ≫ (a k).hom =
        (e' k).hom ≫ (WCone D c i (r' k)).π.app j := (Ha k).2
    change (u ≫ (E k).hom) ≫ (M' k).isoPullback.hom = ((e k).hom ≫ v) ≫ (M' k).isoPullback.hom
    calc
      _ = (u ≫ (L' k).isoPullback.hom) ≫ (a k).hom := by
        simp only [E, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      _ = (L k).isoPullback.hom ≫ (WCone D c i (p' k)).π.app j ≫ (a k).hom := by
        exact (congrArg (· ≫ (a k).hom) hL).symm.trans (Category.assoc _ _ _)
      _ = (L k).isoPullback.hom ≫ (e' k).hom ≫ (WCone D c i (r' k)).π.app j := by rw [hA]
      _ = (e k).hom ≫ (M k).isoPullback.hom ≫ (WCone D c i (r' k)).π.app j := by
        simp only [e', Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]
      _ = _ := by rw [hM, Category.assoc]

end WP.AlgebraicGeometry.MarkedCurves
