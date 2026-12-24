import Papers.WP.Proof.AlgebraicGeometry.ActualSliceOverYonedaPresheaf
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-! The actual map from a local representative to the total presheaf of original slice sections. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace WP.AlgebraicGeometry

variable {C : Type v} [Category.{u} C] {S U : C} (j : U ⟶ S)
  (F : (Over S)ᵒᵖ ⥤ Type u) (X : Over U)
  (e : yoneda.obj X ≅ (Over.map j).op ⋙ F)

private abbrev E := actualSliceOverYonedaEquiv S
private abbrev D := (E (S := S)).inverse.obj F

/-- The local representative yields a map to the actual total presheaf by its universal
original slice section. -/
def actualSliceLocalRepresentativeMap : yoneda.obj X.left ⟶ (D F).left :=
  yonedaEquiv.symm ((actualSliceOverYonedaPoints S F ((Over.map j).obj X)
    (e.hom.app (op X) (𝟙 X))).val)

/-- The local representative keeps the displayed actual base map. -/
theorem actualSliceLocalRepresentativeMap_over :
    actualSliceLocalRepresentativeMap j F X e ≫ (D F).hom = yoneda.map (X.hom ≫ j) := by
  apply yonedaEquiv.injective
  rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map, actualSliceLocalRepresentativeMap,
    Equiv.apply_symm_apply]
  exact (actualSliceOverYonedaPoints S F ((Over.map j).obj X)
    (e.hom.app (op X) (𝟙 X))).property

/-- Evaluation at an actual test arrow uses the same original local representative. -/
theorem actualSliceLocalRepresentativeMap_apply_over {T : Over U} (g : T ⟶ X) :
    (actualSliceLocalRepresentativeMap j F X e).app (op T.left) g.left =
      (actualSliceOverYonedaPoints S F ((Over.map j).obj T) (e.hom.app (op T) g)).val := by
  have he := ConcreteCategory.congr_hom (e.hom.naturality g.op) (𝟙 X)
  change e.hom.app (op T) (g ≫ 𝟙 X) =
    F.map ((Over.map j).map g).op (e.hom.app (op X) (𝟙 X)) at he
  rw [Category.comp_id] at he
  rw [he]
  exact (actualSliceOverYonedaPoints_map S F ((Over.map j).map g)
    (e.hom.app (op X) (𝟙 X))).symm

/-- The pullback of an actual section over `T` to `T ×[S] U` comes from the genuine local
representative, with its exact arrow to `U`. -/
theorem exists_actualSliceLocalRepresentativePullbackArrow (T : Over S) [HasPullback T.hom j]
    (t : (D F).left.obj (op T.left)) (ht : (D F).hom.app (op T.left) t = T.hom) :
    ∃ a : pullback T.hom j ⟶ X.left,
      a ≫ X.hom = pullback.snd T.hom j ∧
        (actualSliceLocalRepresentativeMap j F X e).app _ a =
          (D F).left.map (pullback.fst T.hom j).op t := by
  let Z : Over U := Over.mk (pullback.snd T.hom j)
  let q := pullback.fst T.hom j
  have hp : (D F).hom.app (op Z.left) ((D F).left.map q.op t) = ((Over.map j).obj Z).hom := by
    have hn := ConcreteCategory.congr_hom ((D F).hom.naturality q.op) t
    change (D F).hom.app (op Z.left) ((D F).left.map q.op t) =
      q ≫ (D F).hom.app (op T.left) t at hn
    rw [ht] at hn
    exact hn.trans pullback.condition
  let r := (actualSliceOverYonedaPoints S F ((Over.map j).obj Z)).symm
    ⟨(D F).left.map q.op t, hp⟩
  let a : Z ⟶ X := e.inv.app (op Z) r
  refine ⟨a.left, Over.w a, ?_⟩
  have ha : e.hom.app (op Z) a = r := (e.app (op Z)).toEquiv.apply_symm_apply r
  refine (actualSliceLocalRepresentativeMap_apply_over j F X e a).trans ?_
  rw [ha]
  let points := actualSliceOverYonedaPoints S F ((Over.map j).obj Z)
  exact congrArg Subtype.val (points.apply_symm_apply ⟨(D F).left.map q.op t, hp⟩)

end WP.AlgebraicGeometry
