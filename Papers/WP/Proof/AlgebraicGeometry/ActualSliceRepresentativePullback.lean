import Papers.WP.Proof.AlgebraicGeometry.ActualSliceLocalRepresentativeMap
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-! True local representatives pull back to the actual base change of the original test scheme. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace WP.AlgebraicGeometry

variable {C : Type v} [Category.{u} C] {S U : C} (j : U ⟶ S)
  (F : (Over S)ᵒᵖ ⥤ Type u) (X : Over U) (T : Over S)
  (e : yoneda.obj X ≅ (Over.map j).op ⋙ F) [HasPullback T.hom j]

private abbrev D := (actualSliceOverYonedaEquiv S).inverse.obj F
private abbrev P := actualSliceLocalRepresentativeMap j F X e

private theorem testOver (W : Cᵒᵖ) (f : W.unop ⟶ X.left) :
    (D F).hom.app W ((P j F X e).app W f) = f ≫ X.hom ≫ j := by
  have hApp := NatTrans.congr_app (actualSliceLocalRepresentativeMap_over j F X e) W
  have h := ConcreteCategory.congr_hom hApp f
  exact h

set_option maxHeartbeats 800000 in
-- The two Yoneda comparisons and their pullbacks involve different object and hom universes.
/-- The point of the local chart over the actual base change is the original functor's pullback. -/
theorem exists_actualSliceLocalRepresentative_isPullback
    (t : (D F).left.obj (op T.left)) (ht : (D F).hom.app (op T.left) t = T.hom) :
    ∃ a : pullback T.hom j ⟶ X.left,
      IsPullback (yoneda.map a) (yoneda.map (pullback.fst T.hom j))
        (P j F X e) (yonedaEquiv.symm t) := by
  obtain ⟨a, haU, ha⟩ := exists_actualSliceLocalRepresentativePullbackArrow j F X e T t ht
  let q := pullback.fst T.hom j
  let r := pullback.snd T.hom j
  let p := P j F X e
  have hw : yoneda.map a ≫ p = yoneda.map q ≫ yonedaEquiv.symm t := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, yonedaEquiv_comp, yonedaEquiv_yoneda_map, yonedaEquiv_yoneda_map]
    exact ha
  refine ⟨a, IsPullback.of_forall_isPullback_app fun W => ?_⟩
  rw [Types.isPullback_iff]
  refine ⟨congrArg (fun η => η.app W) hw, ?_, ?_⟩
  · intro m n h
    apply pullback.hom_ext
    · exact h.2
    · have hh : m ≫ a = n ≫ a := h.1
      rw [← haU, ← Category.assoc, ← Category.assoc, hh]
  · intro f g h
    change p.app W f = (D F).left.map g.op t at h
    have hp : (D F).hom.app W (p.app W f) = f ≫ X.hom ≫ j := testOver j F X e W f
    have hq : (D F).hom.app W ((D F).left.map g.op t) = g ≫ T.hom := by
      have hn := ConcreteCategory.congr_hom ((D F).hom.naturality g.op) t
      exact hn.trans (congrArg (g ≫ ·) ht)
    have hbase : g ≫ T.hom = (f ≫ X.hom) ≫ j := by
      rw [Category.assoc, ← hp, h, hq]
    let w := pullback.lift g (f ≫ X.hom) hbase
    have hw₁ : w ≫ q = g := pullback.lift_fst _ _ _
    have hw₂ : w ≫ r = f ≫ X.hom := pullback.lift_snd _ _ _
    let Y : Over U := Over.mk (f ≫ X.hom)
    let b : Y ⟶ X := Over.homMk f
    let c : Y ⟶ X := Over.homMk (w ≫ a) (by
      rw [Category.assoc, haU]; exact hw₂)
    have hwc : p.app W c.left = p.app W b.left := by
      change p.app W (w ≫ a) = p.app W f
      have hNat := ConcreteCategory.congr_hom (p.naturality w.op) a
      change p.app W (w ≫ a) = (D F).left.map w.op (p.app _ a) at hNat
      rw [hNat, ha, ← Functor.map_comp_apply, ← op_comp, hw₁]
      exact h.symm
    have hwc' := (actualSliceLocalRepresentativeMap_apply_over j F X e c).symm.trans
      (hwc.trans (actualSliceLocalRepresentativeMap_apply_over j F X e b))
    have hcb : c = b := by
      apply (e.app (op Y)).toEquiv.injective
      change e.hom.app (op Y) c = e.hom.app (op Y) b
      apply (actualSliceOverYonedaPoints S F ((Over.map j).obj Y)).injective
      exact Subtype.ext hwc'
    exact ⟨w, congrArg (fun m => m.left) hcb, hw₁⟩

end WP.AlgebraicGeometry
