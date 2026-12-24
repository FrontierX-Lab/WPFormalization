import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

/-! Reading the same rational-point fibre in a Cartesian chart. -/

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {C : Type*} [Category C]
variable {P Y T X K : C} {a : P ⟶ Y} {b : P ⟶ T} {f : Y ⟶ X} {g : T ⟶ X}

/-- A rational lift on the base and a rational point of the chart give
the same fibre point in the actual Cartesian square. -/
def actualCartesianRationalPointFibreEquiv (square : IsPullback a b f g) (x : K ⟶ T) :
    { p : K ⟶ P // p ≫ b = x } ≃ { y : K ⟶ Y // y ≫ f = x ≫ g } where
  toFun p := ⟨p.val ≫ a, by rw [Category.assoc, square.w, ← Category.assoc, p.property]⟩
  invFun y := ⟨square.lift y.val x y.property, square.lift_snd _ _ _⟩
  left_inv p := by
    apply Subtype.ext
    apply square.hom_ext
    · exact square.lift_fst _ _ _
    · exact (square.lift_snd _ _ _).trans p.property.symm
  right_inv y := Subtype.ext (square.lift_fst _ _ _)

end WP.AlgebraicGeometry.MarkedCurves
