import Papers.WP.Proof.AlgebraicGeometry.ActualBaseChangedOverlapIsoDescent

/-! Finitely many actual overlap isomorphisms descend together after a
common finite-stage base refinement. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {I : Type} [Category.{0} I] {S : Scheme.{0}}
  (D : I ⥤ Scheme.{0}) (t : D ⟶ (Functor.const I).obj S)

private theorem inv_ground {A B Y : Scheme.{0}} {p : A ⟶ Y} {q : B ⟶ Y}
    (e : A ≅ B) (he : e.hom ≫ q = p) : e.inv ≫ p = q := by
  rw [← he, Iso.inv_hom_id_assoc]

variable {A B : Scheme.{0}} (p : A ⟶ S) (r : B ⟶ S)

/-- Further scalar extension of a finite-stage overlap isomorphism is an
isomorphism with the literal refined hom and inverse. -/
def actualBaseChangedOverlapIso_refine {i j : I} (u : j ⟶ i)
    (a : pullback (t.app i) p ≅ pullback (t.app i) r)
    (ha : a.hom ≫ pullback.fst (t.app i) r = pullback.fst (t.app i) p) :
    pullback (t.app j) p ≅ pullback (t.app j) r where
  hom := actualBaseChangedOverlapMap_refine D t p r u a.hom ha
  inv := actualBaseChangedOverlapMap_refine D t r p u a.inv (inv_ground a ha)
  hom_inv_id := by
    rw [← actualBaseChangedOverlapMap_refine_comp D t p r u p a.hom a.inv ha
      (inv_ground a ha)]
    simp only [Iso.hom_inv_id, actualBaseChangedOverlapMap_refine_id]
  inv_hom_id := by
    rw [← actualBaseChangedOverlapMap_refine_comp D t r p u r a.inv a.hom (inv_ground a ha) ha]
    simp only [Iso.inv_hom_id, actualBaseChangedOverlapMap_refine_id]

variable [IsCofiltered I] (c : Cone D) (q : c.pt ⟶ S) (hq : ∀ i, c.π.app i ≫ t.app i = q)

private abbrev C {X : Scheme.{0}} (f : X ⟶ S) :=
  actualBaseChangedAffineTransitionCone D t f c q hq

/-- A finite family of original scalar overlap isomorphisms descends to
one common base stage, preserving every original overlap identification. -/
theorem exists_finiteActualBaseChangedOverlapIsos_at_finiteStage
    [∀ {i j : I} (u : i ⟶ j), IsAffineHom (D.map u)]
    [∀ i : I, CompactSpace ↥(D.obj i)] [∀ i : I, QuasiSeparatedSpace (D.obj i)]
    (hc : IsLimit c) {J : Type} [Finite J] {A B : J → Scheme.{0}}
    (p : ∀ j, A j ⟶ S) (r : ∀ j, B j ⟶ S)
    [∀ j, QuasiCompact (p j)] [∀ j, QuasiSeparated (p j)]
    [∀ j, LocallyOfFinitePresentation (p j)]
    [∀ j, QuasiCompact (r j)] [∀ j, QuasiSeparated (r j)]
    [∀ j, LocallyOfFinitePresentation (r j)]
    (e : ∀ j, pullback q (p j) ≅ pullback q (r j))
    (he : ∀ j, (e j).hom ≫ pullback.fst q (r j) = pullback.fst q (p j)) :
    ∃ (i : I) (f : ∀ j, pullback (t.app i) (p j) ≅ pullback (t.app i) (r j)),
      ∀ j, (f j).hom ≫ pullback.fst (t.app i) (r j) = pullback.fst (t.app i) (p j) ∧
        (C D t c q hq (p j)).π.app i ≫ (f j).hom = (e j).hom ≫
          (C D t c q hq (r j)).π.app i := by
  classical
  let := Fintype.ofFinite J
  choose i a ha H using fun j ↦ exists_actualBaseChangedOverlapIso_at_finiteStage
    D t (p j) (r j) c q hq hc (e j) (he j)
  obtain ⟨k, hk⟩ := IsCofiltered.inf_objs_exists (Finset.univ.image i)
  let u (j : J) : k ⟶ i j := (hk (Finset.mem_image_of_mem _ (Finset.mem_univ j))).some
  refine ⟨k, fun j ↦ actualBaseChangedOverlapIso_refine D t (p j) (r j) (u j) (a j) (ha j),
    fun j ↦ ⟨?_, ?_⟩⟩
  · exact actualBaseChangedOverlapMap_refine_fst D t (p j) (r j) (u j) (a j).hom (ha j)
  · exact actualBaseChangedOverlapMap_refine_comparison D t (p j) (r j) c q hq (u j)
      (a j).hom (ha j) (e j).hom (he j) (H j)

end WP.AlgebraicGeometry.MarkedCurves
