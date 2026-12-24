import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteStageEtaleOverlapMap
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-! Finiteness of an actual morphism between proper finite-presentation
models descends to a common finite scalar stage. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

private def actualProperFiniteLocus {X Y : Scheme.{0}} (f : X ⟶ Y) [IsProper f] : Y.Opens :=
  ⟨_, (f.isClosedMap _ f.quasiFiniteLocus.isOpen.isClosed_compl).isOpen_compl⟩

private theorem actualProperFiniteLocus_mem {X Y : Scheme.{0}} (f : X ⟶ Y) [IsProper f]
    (y : Y) (h : (f ⁻¹' {y}).Finite) : y ∈ actualProperFiniteLocus f := by
  suffices ∀ x, f x = y → f.QuasiFiniteAt x by simpa [actualProperFiniteLocus, not_imp_not]
  rintro x rfl
  let : Finite (f.fiber (f x)) := (f.fiberHomeo (f x)).finite_iff.mpr h
  exact Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber.mpr (isOpen_discrete _)

private theorem actualProperFiniteLocus_restrict {X Y : Scheme.{0}} (f : X ⟶ Y) [IsProper f] :
    IsFinite (f ∣_ actualProperFiniteLocus f) := by
  let V := actualProperFiniteLocus f
  suffices LocallyQuasiFinite (f ∣_ V) from IsFinite.of_isProper_of_locallyQuasiFinite _
  rw [← Scheme.Hom.quasiFiniteLocus_eq_top_iff]
  ext x
  have hx : f.QuasiFiniteAt ((f ⁻¹ᵁ V).ι x) := by
    by_contra h
    exact x.2 ⟨_, h, rfl⟩
  rw [← Scheme.Hom.quasiFiniteAt_comp_iff_of_isOpenImmersion, ← morphismRestrict_ι,
      Scheme.Hom.quasiFiniteAt_comp_iff] at hx
  simpa using hx

private theorem actualProperFiniteLocus_preimage_eq_top
    {P T X Y : Scheme.{0}} {f : P ⟶ T} {g : P ⟶ X} {v : T ⟶ Y} {a : X ⟶ Y}
    (H : IsPullback f g v a) [IsFinite f] [IsProper a] :
    v ⁻¹ᵁ actualProperFiniteLocus a = ⊤ := by
  apply top_unique
  intro x _
  change v x ∈ actualProperFiniteLocus a
  apply actualProperFiniteLocus_mem
  have h := Scheme.image_preimage_eq_of_isPullback H ({x} : Set T)
  simp only [Set.image_singleton] at h
  rw [← h]
  exact (f.finite_preimage_singleton x).image g

private theorem actualFinite_of_cartesian_through_open
    {P T X Y : Scheme.{0}} {f : P ⟶ T} {g : P ⟶ X} {v : T ⟶ Y} {a : X ⟶ Y}
    (H : IsPullback f g v a) (U : Y.Opens) (hU : v ⁻¹ᵁ U = ⊤)
    (h : IsFinite (a ∣_ U)) : IsFinite f := by
  have hRange : Set.range v ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    change x ∈ v ⁻¹ᵁ U
    rw [hU]
    exact Set.mem_univ _
  let b := IsOpenImmersion.lift U.ι v hRange
  have hb : b ≫ U.ι = v := IsOpenImmersion.lift_fac _ _ _
  have H' : IsPullback g f a (b ≫ U.ι) := hb.symm ▸ H.flip
  exact MorphismProperty.of_isPullback (P := @IsFinite)
    (H'.of_right' (isPullback_morphismRestrict a U).flip) h

variable {I : Type} [Category.{0} I] [IsCofiltered I] {S X Y : Scheme.{0}}
  (D : I ⥤ Scheme.{0}) (t : D ⟶ (Functor.const I).obj S)
  (p : X ⟶ S) (r : Y ⟶ S)

private abbrev A := actualBaseChangedAffineTransitionDiagram D t r
private abbrev B := actualBaseChangedAffineTransitionDiagram D t p

variable (c : Cone D) (q : c.pt ⟶ S) (hq : ∀ i, c.π.app i ≫ t.app i = q)

private abbrev L := actualBaseChangedAffineTransitionCone D t r c q hq
private abbrev M := actualBaseChangedAffineTransitionCone D t p c q hq

set_option maxHeartbeats 1600000 in
-- Both literal transition comparisons are retained when cutting the finite locus.
/-- An actual finite map over the limit descends to a finite map of the
same chosen proper models. -/
theorem exists_actualBaseChangedFiniteMorphism_at_finiteStage
    [∀ i, IsAffine (D.obj i)] [∀ {i j : I} (u : i ⟶ j), IsAffineHom (D.map u)]
    [IsProper p] [IsProper r] [LocallyOfFinitePresentation p] (hc : IsLimit c)
    (f : pullback q r ⟶ pullback q p) (hf : f ≫ pullback.fst q p = pullback.fst q r)
    [IsFinite f] :
    ∃ (j : I) (a : (A D t r).obj j ⟶ (B D t p).obj j),
      IsFinite a ∧ a ≫ pullback.fst (t.app j) p = pullback.fst (t.app j) r ∧
      (L D t r c q hq).π.app j ≫ a = f ≫ (M D t p c q hq).π.app j := by
  have _ (i : I) : CompactSpace ↥(D.obj i) := inferInstance
  have _ (i : I) : QuasiSeparatedSpace ↥(D.obj i) := inferInstance
  obtain ⟨i, a, ha, H⟩ := exists_actualBaseChangedOverlapMap_at_finiteStage D t r p c q hq hc f hf
  let p' := pullback.fst (t.app i) p
  let r' := pullback.fst (t.app i) r
  let : IsProper p' := MorphismProperty.pullback_fst _ _ inferInstance
  let : IsProper r' := MorphismProperty.pullback_fst _ _ inferInstance
  let : IsProper (a ≫ p') := ha.symm ▸ ‹IsProper r'›
  let : IsProper a := IsProper.of_comp a p'
  let U := actualProperFiniteLocus a
  have hTop : (M D t p c q hq).π.app i ⁻¹ᵁ U = ⊤ :=
    actualProperFiniteLocus_preimage_eq_top
      (actualBaseChangedOverlapMap_limit_isPullback D t p r c q hq a ha f hf H)
  let DB := B D t p
  let CB := M D t p c q hq
  let hCB := actualBaseChangedAffineTransitionCone_isLimit D t p c q hq hc
  let _ {i j : I} (u : i ⟶ j) : IsAffineHom (DB.map u) := inferInstanceAs
    (IsAffineHom ((actualBaseChangedAffineTransitionDiagram D t p).map u))
  let _ (i : I) : CompactSpace ↥(DB.obj i) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.fst (t.app i) p)
  obtain ⟨j, v, hv⟩ := exists_map_eq_top DB CB hCB U hTop
  let a' := actualBaseChangedOverlapMap_refine D t r p v a ha
  have hFin : IsFinite a' := actualFinite_of_cartesian_through_open
    (actualBaseChangedOverlapMap_refine_isPullback D t p r v a ha) U hv
    (actualProperFiniteLocus_restrict a)
  exact ⟨j, a', hFin, actualBaseChangedOverlapMap_refine_fst D t r p v a ha,
    actualBaseChangedOverlapMap_refine_comparison D t r p c q hq v a ha f hf H⟩

end WP.AlgebraicGeometry.MarkedCurves
