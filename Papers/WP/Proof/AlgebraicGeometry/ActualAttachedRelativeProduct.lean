import Papers.WP.Proof.AlgebraicGeometry.ActualAttachedRationalFamily
import Papers.WP.Proof.AlgebraicGeometry.ActualAttachedFamilyProperties

/-! The ambient product of a joined family after arbitrary change of base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.IdealSheafData

namespace WP.AlgebraicGeometry.MarkedCurves.SepTree.Attach

variable {S X Y Z T U W : Scheme.{0}} {p : X ⟶ S} {q : Y ⟶ S} {f : Z ⟶ X} {g : Z ⟶ Y}
    {a : S ⟶ X} {b : S ⟶ Y} {i : X ⟶ Z} {j : Y ⟶ Z}

open Cutting

theorem product_change (h : IsPullback f g p q) (y : T ⟶ S) :
    IsPullback (fibreMap y f (rfl : f ≫ p = _)) (fibreMap y g h.w.symm)
      (pullback.snd p y) (pullback.snd q y) := by
  refine IsPullback.mk' (by rw [fibreMap_snd, fibreMap_snd]) ?_ ?_
  · intro A u v hu hv
    apply pullback.hom_ext
    · apply h.hom_ext
      · simpa only [Category.assoc, fibreMap_fst]
          using congrArg (· ≫ pullback.fst p y) hu
      · simpa only [Category.assoc, fibreMap_fst]
          using congrArg (· ≫ pullback.fst q y) hv
    · simpa only [Category.assoc, fibreMap_snd] using congrArg (· ≫ pullback.snd p y) hu
  · intro A u v e
    have he : (u ≫ pullback.fst p y) ≫ p = (v ≫ pullback.fst q y) ≫ q := by
      rw [Category.assoc, pullback.condition, ← Category.assoc, e, Category.assoc,
        Category.assoc, pullback.condition]
    let z := h.lift _ _ he
    have hz : z ≫ f ≫ p = (u ≫ pullback.snd p y) ≫ y := by
      rw [← Category.assoc, h.lift_fst, Category.assoc, pullback.condition, Category.assoc]
    refine ⟨pullback.lift _ _ hz, ?_, ?_⟩
    · apply pullback.hom_ext
      · rw [Category.assoc, fibreMap_fst, pullback.lift_fst_assoc, h.lift_fst]
      · rw [Category.assoc, fibreMap_snd, pullback.lift_snd]
    · apply pullback.hom_ext
      · rw [Category.assoc, fibreMap_fst, pullback.lift_fst_assoc, h.lift_snd]
      · rw [Category.assoc, fibreMap_snd, pullback.lift_snd, e]

def changeSection (y : T ⟶ S) (ha : a ≫ p = 𝟙 S) : T ⟶ pullback p y :=
  pullback.lift (y ≫ a) (𝟙 T) (by rw [Category.assoc, ha, Category.comp_id, Category.id_comp])

theorem section_fst (y : T ⟶ S) (ha : a ≫ p = 𝟙 S) :
    changeSection y ha ≫ pullback.fst p y = y ≫ a := pullback.lift_fst _ _ _

theorem section_snd (y : T ⟶ S) (ha : a ≫ p = 𝟙 S) :
    changeSection y ha ≫ pullback.snd p y = 𝟙 _ := pullback.lift_snd _ _ _

end WP.AlgebraicGeometry.MarkedCurves.SepTree.Attach
