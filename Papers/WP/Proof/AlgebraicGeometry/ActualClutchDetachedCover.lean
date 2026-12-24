import Papers.WP.Proof.AlgebraicGeometry.ActualClutchRetractSection

/-! The scheme theoretic intersection of two attached pieces after arbitrary base change. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Detach


open SepTree.Cutting

variable {S T X Y Z : Scheme.{0}} {p : X ⟶ S} {q : Y ⟶ S} {r : Z ⟶ S}
    {a : S ⟶ X} {b : S ⟶ Y} {i : X ⟶ Z} {j : Y ⟶ Z}

def sec (y : T ⟶ S) (ha : a ≫ p = 𝟙 _) : T ⟶ pullback p y :=
  pullback.lift (y ≫ a) (𝟙 _) (by rw [Category.assoc,ha,Category.comp_id,Category.id_comp])

@[reassoc]
theorem sec_fst (y : T ⟶ S) (ha : a ≫ p = 𝟙 _) :
    sec y ha ≫ pullback.fst p y = y ≫ a :=
  pullback.lift_fst _ _ _

@[reassoc]
theorem sec_snd (y : T ⟶ S) (ha : a ≫ p = 𝟙 _) :
    sec y ha ≫ pullback.snd p y = 𝟙 _ :=
  pullback.lift_snd _ _ _

theorem sec_square (y : T ⟶ S) (ha : a ≫ p = 𝟙 _) :
    IsPullback (sec y ha) y (pullback.fst p y) a := by
  apply IsPullback.of_right _ (sec_fst y ha) (IsPullback.of_hasPullback p y).flip
  rw [sec_snd,ha]
  exact IsPullback.of_horiz_isIso (CommSq.mk (by simp))

theorem cover [IsClosedImmersion i] [IsClosedImmersion j]
    (ha : a ≫ p = 𝟙 _) (hb : b ≫ q = 𝟙 _) (hi : i ≫ r = p) (hj : j ≫ r = q)
    (hs : IsPullback a b i j) (hc : Set.range i ∪ Set.range j = Set.univ) (y : T ⟶ S) :
    IsClosedImmersion (fibreMap y i hi) ∧ IsClosedImmersion (fibreMap y j hj) ∧
    IsPullback (sec y ha) (sec y hb)
      (fibreMap y i hi) (fibreMap y j hj) ∧
    Set.range (fibreMap y i hi) ∪ Set.range (fibreMap y j hj) = Set.univ := by
  refine ⟨MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    (fibreMap_pullback y i hi).flip inferInstance,
    MorphismProperty.of_isPullback (P := @IsClosedImmersion)
      (fibreMap_pullback y j hj).flip inferInstance,?_,?_⟩
  · have he : sec y ha ≫ fibreMap y i hi =
        sec y hb ≫ fibreMap y j hj := by
      apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, fibreMap_fst, fibreMap_fst,
          sec_fst_assoc, sec_fst_assoc, hs.w]
      rw [Category.assoc, Category.assoc, fibreMap_snd, fibreMap_snd,
        sec_snd, sec_snd]
    apply IsPullback.of_bot _ he (fibreMap_pullback y j hj)
    rw [sec_fst, fibreMap_fst]
    exact (sec_square y ha).paste_vert hs
  apply Set.eq_univ_of_forall
  intro z
  exact (hc.symm.le (Set.mem_univ (pullback.fst r y z))).imp
    (fibreMap_mem_range y i hi z) (fibreMap_mem_range y j hj z)

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Detach
