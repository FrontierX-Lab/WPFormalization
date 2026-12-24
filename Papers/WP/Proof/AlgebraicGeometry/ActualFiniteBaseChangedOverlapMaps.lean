import Papers.WP.Proof.AlgebraicGeometry.ActualBaseChangedOverlapMapEqualityDescent

/-! Simultaneous finite descent for maps of scalar-extended schemes, together
with simultaneous descent of their equations at a common refinement. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {I : Type} [Category.{0} I] [IsCofiltered I] {S : Scheme.{0}}
  (D : I ⥤ Scheme.{0}) (t : D ⟶ (Functor.const I).obj S)
  (c : Cone D) (q : c.pt ⟶ S) (hq : ∀ i, c.π.app i ≫ t.app i = q)

private abbrev C {X : Scheme.{0}} (f : X ⟶ S) :=
  actualBaseChangedAffineTransitionCone D t f c q hq

/-- Every map in a finite family of actual scalar-extended schemes descends
together to a common stage, retaining its prescribed base and readout. -/
theorem exists_finiteActualBaseChangedOverlapMaps_at_finiteStage
    [∀ {i j : I} (u : i ⟶ j), IsAffineHom (D.map u)]
    [∀ i : I, CompactSpace ↥(D.obj i)] [∀ i : I, QuasiSeparatedSpace (D.obj i)]
    (hc : IsLimit c) {J : Type} [Finite J] {A B : J → Scheme.{0}}
    (p : ∀ j, A j ⟶ S) (r : ∀ j, B j ⟶ S)
    [∀ j, QuasiCompact (p j)] [∀ j, QuasiSeparated (p j)]
    [∀ j, LocallyOfFinitePresentation (r j)]
    (e : ∀ j, pullback q (p j) ⟶ pullback q (r j))
    (he : ∀ j, e j ≫ pullback.fst q (r j) = pullback.fst q (p j)) :
    ∃ (i : I) (f : ∀ j, pullback (t.app i) (p j) ⟶ pullback (t.app i) (r j)),
      ∀ j, f j ≫ pullback.fst (t.app i) (r j) = pullback.fst (t.app i) (p j) ∧
        (C D t c q hq (p j)).π.app i ≫ f j =
          e j ≫ (C D t c q hq (r j)).π.app i := by
  classical
  let := Fintype.ofFinite J
  choose i a ha H using fun j ↦ exists_actualBaseChangedOverlapMap_at_finiteStage
    D t (p j) (r j) c q hq hc (e j) (he j)
  obtain ⟨k, hk⟩ := IsCofiltered.inf_objs_exists (Finset.univ.image i)
  let u (j : J) : k ⟶ i j := (hk (Finset.mem_image_of_mem _ (Finset.mem_univ j))).some
  refine ⟨k, fun j ↦ actualBaseChangedOverlapMap_refine D t (p j) (r j) (u j) (a j) (ha j),
    fun j ↦ ⟨?_, ?_⟩⟩
  · exact actualBaseChangedOverlapMap_refine_fst D t (p j) (r j) (u j) (a j) (ha j)
  · exact actualBaseChangedOverlapMap_refine_comparison D t (p j) (r j) c q hq (u j)
      (a j) (ha j) (e j) (he j) (H j)

/-- A finite set of equations between maps of scalar extensions holds after
one common refinement if all equations hold on the original schemes. -/
theorem exists_finiteActualBaseChangedOverlapMapEqualities_at_finiteStage
    [∀ {i j : I} (u : i ⟶ j), IsAffineHom (D.map u)]
    [∀ i : I, CompactSpace ↥(D.obj i)]
    (hc : IsLimit c) {J : Type} [Finite J] {A B : J → Scheme.{0}}
    (p : ∀ j, A j ⟶ S) (r : ∀ j, B j ⟶ S)
    [∀ j, QuasiCompact (p j)] [∀ j, LocallyOfFiniteType (r j)]
    (i : I)
    (a b : ∀ j, pullback (t.app i) (p j) ⟶ pullback (t.app i) (r j))
    (ha : ∀ j, a j ≫ pullback.fst (t.app i) (r j) = pullback.fst (t.app i) (p j))
    (hb : ∀ j, b j ≫ pullback.fst (t.app i) (r j) = pullback.fst (t.app i) (p j))
    (H : ∀ j, (C D t c q hq (p j)).π.app i ≫ a j =
      (C D t c q hq (p j)).π.app i ≫ b j) :
    ∃ (k : I) (u : k ⟶ i), ∀ j,
      actualBaseChangedOverlapMap_refine D t (p j) (r j) u (a j) (ha j) =
        actualBaseChangedOverlapMap_refine D t (p j) (r j) u (b j) (hb j) := by
  classical
  choose k u H' using fun j ↦
    exists_actualBaseChangedOverlapMap_refine_eq D t (p j) (r j) c q hq hc
      (a j) (b j) (ha j) (hb j) (H j)
  obtain ⟨k', u', v, hv⟩ := IsCofiltered.wideCospan u
  refine ⟨k', u', fun j ↦ ?_⟩
  rw [← hv j]
  apply pullback.hom_ext
  · simp only [actualBaseChangedOverlapMap_refine_fst]
  · rw [actualBaseChangedOverlapMap_refine_snd, actualBaseChangedOverlapMap_refine_snd,
      Functor.map_comp, Category.assoc, Category.assoc]
    have h := congrArg (· ≫ pullback.snd (t.app (k j)) (r j)) (H' j)
    rw [actualBaseChangedOverlapMap_refine_snd, actualBaseChangedOverlapMap_refine_snd] at h
    rw [h]

end WP.AlgebraicGeometry.MarkedCurves
