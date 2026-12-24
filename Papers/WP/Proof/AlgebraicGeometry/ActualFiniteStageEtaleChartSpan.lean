import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteStageEtaleOverlapMap

/-! A common affine coefficient stage for a finite family of actual étale
maps with a single source. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {I J : Type} [Category.{0} I] [IsCofiltered I] [Finite J]
  {S X : Scheme.{0}} (D : I ⥤ Scheme.{0}) (t : D ⟶ (Functor.const I).obj S)
  (r : X ⟶ S) {Y : J → Scheme.{0}} (p : ∀ l, Y l ⟶ S)
  (c : Cone D) (q : c.pt ⟶ S) (hq : ∀ i, c.π.app i ≫ t.app i = q)

set_option maxHeartbeats 1500000 in
-- Retain each genuine finite-stage comparison through a common cofiltered refinement.
/-- All the original maps descend to a single actual point of the
coefficient diagram. Each comparison retains both the base map and the
value of the original map on the limit chart. -/
theorem exists_actualFiniteStageEtaleChartSpan
    [∀ i, IsAffine (D.obj i)] [∀ i, IsLocallyNoetherian (D.obj i)]
    [∀ {i j : I} (u : i ⟶ j), IsAffineHom (D.map u)]
    [QuasiCompact r] [QuasiSeparated r] [LocallyOfFinitePresentation r]
    [∀ l, LocallyOfFinitePresentation (p l)] (hc : IsLimit c)
    (f : ∀ l, pullback q r ⟶ pullback q (p l))
    (hf : ∀ l, f l ≫ pullback.fst q (p l) = pullback.fst q r)
    [∀ l, Etale (f l)] :
    ∃ (k : I) (a : ∀ l, pullback (t.app k) r ⟶ pullback (t.app k) (p l)),
      (∀ l, Etale (a l)) ∧
      (∀ l, a l ≫ pullback.fst (t.app k) (p l) = pullback.fst (t.app k) r) ∧
      ∀ l, (actualBaseChangedAffineTransitionCone D t r c q hq).π.app k ≫ a l =
        f l ≫ (actualBaseChangedAffineTransitionCone D t (p l) c q hq).π.app k := by
  classical
  let _ := Fintype.ofFinite J
  choose i g hEtale hBase hRead using fun l : J ↦
    exists_actualBaseChangedEtaleOverlapMap_at_finiteStage
      D t (p l) r c q hq hc (f l) (hf l)
  obtain ⟨k, hk⟩ := IsCofiltered.inf_objs_exists (Finset.univ.image i)
  let u (l : J) : k ⟶ i l := (hk (Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩)).some
  let a (l : J) := actualBaseChangedOverlapMap_refine D t r (p l) (u l) (g l) (hBase l)
  refine ⟨k, a, ?_, ?_, ?_⟩
  · intro l
    exact MorphismProperty.of_isPullback
      (actualBaseChangedOverlapMap_refine_isPullback D t (p l) r (u l) (g l) (hBase l)).flip
        (hEtale l)
  · intro l
    exact actualBaseChangedOverlapMap_refine_fst D t r (p l) (u l) (g l) (hBase l)
  · intro l
    exact actualBaseChangedOverlapMap_refine_comparison D t r (p l) c q hq
      (u l) (g l) (hBase l) (f l) (hf l) (hRead l)

end WP.AlgebraicGeometry.MarkedCurves
