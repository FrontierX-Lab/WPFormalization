import Papers.WP.Proof.AlgebraicGeometry.ActualBaseChangedOverlapMapDescent

/-! The algebraic refinement of actual overlap morphisms preserves its
Cartesian comparisons and original base morphism. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {I : Type} [Category.{0} I] {S A B : Scheme.{0}}
  (D : I ⥤ Scheme.{0}) (t : D ⟶ (Functor.const I).obj S)
  (p : A ⟶ S) (r : B ⟶ S)

private abbrev P := actualBaseChangedAffineTransitionDiagram D t p

/-- The actual refinement of a finite-stage overlap morphism along an
actual base transition. -/
def actualBaseChangedOverlapMap_refine {i j : I} (v : j ⟶ i)
    (a : pullback (t.app i) p ⟶ pullback (t.app i) r)
    (h : a ≫ pullback.fst (t.app i) r = pullback.fst (t.app i) p) :
    pullback (t.app j) p ⟶ pullback (t.app j) r :=
  pullback.lift (pullback.fst (t.app j) p)
    ((P D t p).map v ≫ a ≫ pullback.snd (t.app i) r) (by
      simp only [Category.assoc]
      rw [← pullback.condition (f := t.app i) (g := r), reassoc_of% h, ← Category.assoc]
      rw [show (P D t p).map v ≫ pullback.fst (t.app i) p =
        pullback.fst (t.app j) p ≫ D.map v from pullback.lift_fst _ _ _,
        Category.assoc]
      have hv : D.map v ≫ t.app i = t.app j := by
        simpa only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id] using
          t.naturality v
      rw [hv])

@[reassoc (attr := simp)]
theorem actualBaseChangedOverlapMap_refine_fst {i j : I} (v : j ⟶ i)
    (a : pullback (t.app i) p ⟶ pullback (t.app i) r)
    (h : a ≫ pullback.fst (t.app i) r = pullback.fst (t.app i) p) :
    actualBaseChangedOverlapMap_refine D t p r v a h ≫ pullback.fst (t.app j) r =
      pullback.fst (t.app j) p :=
  pullback.lift_fst _ _ _

@[reassoc]
theorem actualBaseChangedOverlapMap_refine_snd {i j : I} (v : j ⟶ i)
    (a : pullback (t.app i) p ⟶ pullback (t.app i) r)
    (h : a ≫ pullback.fst (t.app i) r = pullback.fst (t.app i) p) :
    actualBaseChangedOverlapMap_refine D t p r v a h ≫ pullback.snd (t.app j) r =
      (P D t p).map v ≫ a ≫ pullback.snd (t.app i) r :=
  pullback.lift_snd _ _ _

/-- The refined overlap makes exactly the square induced by the original
morphism at the previous stage commute. -/
@[reassoc]
theorem actualBaseChangedOverlapMap_refine_naturality {i j : I} (v : j ⟶ i)
    (a : pullback (t.app i) p ⟶ pullback (t.app i) r)
    (h : a ≫ pullback.fst (t.app i) r = pullback.fst (t.app i) p) :
    actualBaseChangedOverlapMap_refine D t p r v a h ≫ (P D t r).map v =
      (P D t p).map v ≫ a := by
  apply pullback.hom_ext
  · rw [Category.assoc, show (P D t r).map v ≫ pullback.fst (t.app i) r =
      pullback.fst (t.app j) r ≫ D.map v from pullback.lift_fst _ _ _,
      actualBaseChangedOverlapMap_refine_fst_assoc, Category.assoc, h]
    exact (pullback.lift_fst _ _ _).symm
  · rw [Category.assoc, show (P D t r).map v ≫ pullback.snd (t.app i) r =
      pullback.snd (t.app j) r from pullback.lift_snd _ _ _, actualBaseChangedOverlapMap_refine_snd,
      Category.assoc]

end WP.AlgebraicGeometry.MarkedCurves
