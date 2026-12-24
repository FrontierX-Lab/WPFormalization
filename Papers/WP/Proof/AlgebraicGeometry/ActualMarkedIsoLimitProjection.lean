import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedParameterCartesianMap
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteBaseChangedOverlapIsos
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteStageDisjointSections
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteAffineTransitionDescent

/-! An actual marked isomorphism between scalar extensions descends
with every ordered mark and the actual morphism on the limit. -/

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
theorem exists_actualMarkedIso_at_stage_with_projection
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
      (actualBaseChangedAffineTransitionCone D t p c q hq).π.app i ≫
          f.hom ≫ pullback.snd (t.app i) r = e.hom ≫ pullback.snd q r ∧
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
  refine ⟨k, f', actualBaseChangedOverlapMap_refine_fst D t p r u f.hom hf, ?_, fun j ↦ ?_⟩
  · change (C A p).π.app k ≫ actualBaseChangedOverlapMap_refine D t p r u f.hom hf ≫
      pullback.snd (t.app k) r = _
    rw [actualBaseChangedOverlapMap_refine_snd, ← Category.assoc, (C A p).w u,
      ← Category.assoc, hComp, Category.assoc]
    exact congrArg (fun z => e.hom ≫ z) (pullback.lift_snd _ _ _)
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

private theorem actualScalarSection_symmetry {X T : Scheme.{0}} {n : ℕ}
    (f : T ⟶ S) (p : X ⟶ S)
    (a : Fin n → (S ⟶ X)) (ha : ∀ i, a i ≫ p = 𝟙 _) (i : Fin n) :
    actualScalarSection f p (a i) (ha i) ≫ (pullbackSymmetry f p).hom =
      cartesianMarks p f a ha i := by
  apply pullback.hom_ext <;>
    simp only [Category.assoc, pullbackSymmetry_hom_comp_fst, pullbackSymmetry_hom_comp_snd,
      actualScalarSection_fst, actualScalarSection_snd, cartesianMarks_fst, cartesianMarks_snd]

include hq in
/-- The comparison descended to a stage recovers the original total morphism
on the original limit test after projection to its target. -/
theorem exists_actualCartesianMarkedIso_at_stage
    [∀ {i j : I} (u : i ⟶ j), IsAffineHom (D.map u)]
    [∀ i : I, CompactSpace ↥(D.obj i)] [∀ i : I, QuasiSeparatedSpace ↥(D.obj i)]
    [QuasiCompact p] [QuasiSeparated p] [LocallyOfFinitePresentation p]
    [QuasiCompact r] [QuasiSeparated r] [LocallyOfFinitePresentation r] (hc : IsLimit c)
    {n : ℕ} (a : Fin n → (S ⟶ A)) (ha : ∀ j, a j ≫ p = 𝟙 _)
    (b : Fin n → (S ⟶ B)) (hb : ∀ j, b j ≫ r = 𝟙 _)
    (e : MarkedFamilyIso (pullback.snd p q) (pullback.snd r q)
      (cartesianMarks p q a ha) (cartesianMarks r q b hb)) :
    ∃ (i : I) (f : MarkedFamilyIso (pullback.snd p (t.app i)) (pullback.snd r (t.app i))
      (cartesianMarks p (t.app i) a ha) (cartesianMarks r (t.app i) b hb)),
      markedCartesianRestriction p (t.app i) (c.π.app i) q (hq i) ≫ f.iso.hom ≫
        pullback.fst r (t.app i) = e.iso.hom ≫ pullback.fst r q := by
  let E := (pullbackSymmetry q p) ≪≫ e.iso ≪≫ (pullbackSymmetry q r).symm
  have hE : E.hom ≫ pullback.fst q r = pullback.fst q p := by
    have hOver : e.iso.hom ≫ pullback.snd r q = pullback.snd p q := e.hom_over
    change (pullbackSymmetry q p).hom ≫ e.iso.hom ≫ (pullbackSymmetry q r).inv ≫
      pullback.fst q r = _
    rw [pullbackSymmetry_inv_comp_fst, hOver, pullbackSymmetry_hom_comp_snd]
  have hm (j : Fin n) : actualScalarSection q p (a j) (ha j) ≫ E.hom =
      actualScalarSection q r (b j) (hb j) := by
    change actualScalarSection q p (a j) (ha j) ≫
      (pullbackSymmetry q p).hom ≫ e.iso.hom ≫ (pullbackSymmetry q r).inv = _
    rw [← Category.assoc, actualScalarSection_symmetry, ← Category.assoc, e.marks,
      ← actualScalarSection_symmetry q r b hb, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  obtain ⟨i, f, hf, hproj, hMarks⟩ :=
    exists_actualMarkedIso_at_stage_with_projection D t p r c q hq hc
      a ha b hb E hE hm
  let s := t.app i
  let F := (pullbackSymmetry s p).symm ≪≫ f ≪≫ pullbackSymmetry s r
  refine ⟨i, ⟨F, ?_, fun j ↦ ?_⟩, ?_⟩
  · have hf' : f.hom ≫ pullback.fst s r = pullback.fst s p := hf
    change (pullbackSymmetry s p).inv ≫ f.hom ≫ (pullbackSymmetry s r).hom ≫
      pullback.snd r s = pullback.snd p s
    rw [pullbackSymmetry_hom_comp_snd, hf', pullbackSymmetry_inv_comp_fst]
  · rw [← actualScalarSection_symmetry s p a ha]
    change (actualScalarSection s p (a j) (ha j) ≫ (pullbackSymmetry s p).hom) ≫
      (pullbackSymmetry s p).inv ≫ f.hom ≫ (pullbackSymmetry s r).hom = _
    rw [Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc, hMarks,
      actualScalarSection_symmetry]
  · let u := markedCartesianRestriction p s (c.π.app i) q (hq i)
    let j := (actualBaseChangedAffineTransitionCone D t p c q hq).π.app i
    have hu : (pullbackSymmetry q p).hom ≫ u ≫ (pullbackSymmetry s p).inv = j := by
      apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, pullbackSymmetry_inv_comp_fst,
          show u ≫ pullback.snd p s = pullback.snd p q ≫ c.π.app i from pullback.lift_snd _ _ _,
          pullbackSymmetry_hom_comp_snd_assoc]
        exact (pullback.lift_fst _ _ _).symm
      · rw [Category.assoc, Category.assoc, pullbackSymmetry_inv_comp_snd,
          show u ≫ pullback.fst p s = pullback.fst p q from pullback.lift_fst _ _ _,
          pullbackSymmetry_hom_comp_fst]
        exact (pullback.lift_snd _ _ _).symm
    apply (cancel_epi (pullbackSymmetry q p).hom).mp
    change (pullbackSymmetry q p).hom ≫ u ≫ ((pullbackSymmetry s p).inv ≫ f.hom ≫
      (pullbackSymmetry s r).hom) ≫ pullback.fst r s = _
    rw [Category.assoc (pullbackSymmetry s p).inv, Category.assoc f.hom,
      pullbackSymmetry_hom_comp_fst, ← Category.assoc u, ← Category.assoc, hu]
    change j ≫ f.hom ≫ pullback.snd s r = _
    rw [show j ≫ f.hom ≫ pullback.snd s r = E.hom ≫ pullback.snd q r from hproj]
    change ((pullbackSymmetry q p).hom ≫ e.iso.hom ≫ (pullbackSymmetry q r).inv) ≫
      pullback.snd q r = _
    rw [Category.assoc, Category.assoc, pullbackSymmetry_inv_comp_snd]

open MarkedParameter Opposite

include hq in
/-- Morphisms into a representing scheme of the original diagonal factor through
a finite stage of every affine transition limit, as maps over the original base. -/
theorem actualMarkedIsoRepresentative_factors_through_stage
    [∀ {i j : I} (u : i ⟶ j), IsAffineHom (D.map u)]
    [∀ i : I, CompactSpace ↥(D.obj i)] [∀ i : I, QuasiSeparatedSpace ↥(D.obj i)]
    (hc : IsLimit c) {g n : ℕ} (F G : StableMarkedCurveFamily S g n) (Y : Over S)
    (E : (actualStableMarkedIsomorphismFppfSheaf F G).obj.RepresentableBy Y)
    (x : c.pt ⟶ Y.left) (hx : x ≫ Y.hom = q) :
    ∃ (i : I) (y : D.obj i ⟶ Y.left), y ≫ Y.hom = t.app i ∧ c.π.app i ≫ y = x := by
  let P := F.prestable.projection
  let Q := G.prestable.projection
  let : IsProper P := F.prestable.proper
  let : IsProper Q := G.prestable.proper
  let : LocallyOfFinitePresentation P := F.prestable.lfp
  let : LocallyOfFinitePresentation Q := G.prestable.lfp
  let X : Over.mk q ⟶ Y := Over.homMk x hx
  let e : cartesianStableFamily F q ⟶ cartesianStableFamily G q := E.homEquiv X
  obtain ⟨i, f, hf⟩ := exists_actualCartesianMarkedIso_at_stage D t P Q c q hq hc
    F.prestable.marks F.prestable.section_eq G.prestable.marks G.prestable.section_eq e
  let T := Over.mk (t.app i)
  let V := Over.mk q
  let k : V ⟶ T := Over.homMk (c.π.app i) (hq i)
  let y : T ⟶ Y := E.homEquiv.symm f
  have hy : k ≫ y = X := by
    apply E.homEquiv.injective
    rw [E.homEquiv_comp, show E.homEquiv y = f from E.homEquiv.apply_symm_apply _]
    apply MarkedParameter.ext F G (T := V)
    exact (stableMarkedPullHomRestriction_fst F G T.hom T.hom f k.left V.hom V.hom
      (Over.w k) (Over.w k)).trans hf
  exact ⟨i, y.left, Over.w y, congrArg (fun z : V ⟶ Y => z.left) hy⟩

end WP.AlgebraicGeometry.MarkedCurves
