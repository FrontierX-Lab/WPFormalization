import Mathlib.AlgebraicGeometry.FunctionField

/-! Stalk pullback compatibility at fixed specialization points of a scheme isomorphism. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X Y : Scheme}

/-- The actual pullback on a stalk when both source and target points are named. -/
def stalkIsoAtImage (e : X ≅ Y) (x : X) (y : Y) (h : e.hom x = y) :
    Y.presheaf.stalk y ≅ X.presheaf.stalk x :=
  Y.presheaf.stalkCongr (.of_eq h.symm) ≪≫ asIso (e.hom.stalkMap x)

theorem stalkIsoAtImage_specializes (e : X ≅ Y) (x x' : X) (y y' : Y)
    (hx : e.hom x = y) (hx' : e.hom x' = y') (hX : x ⤳ x') (hY : y ⤳ y') :
    Y.presheaf.stalkSpecializes hY ≫ (stalkIsoAtImage e x y hx).hom =
      (stalkIsoAtImage e x' y' hx').hom ≫ X.presheaf.stalkSpecializes hX := by
  let c := Y.presheaf.stalkCongr (Inseparable.of_eq hx.symm)
  let c' := Y.presheaf.stalkCongr (Inseparable.of_eq hx'.symm)
  have ht :
      Y.presheaf.stalkSpecializes hY ≫ c.hom =
        c'.hom ≫ Y.presheaf.stalkSpecializes (e.hom.base.hom.map_specializes hX) := by
    simp only [c, c', TopCat.Presheaf.stalkCongr_hom, TopCat.Presheaf.stalkSpecializes_comp]
  change Y.presheaf.stalkSpecializes hY ≫ c.hom ≫ e.hom.stalkMap x =
    (c'.hom ≫ e.hom.stalkMap x') ≫ X.presheaf.stalkSpecializes hX
  rw [← Category.assoc, ht, Category.assoc, e.hom.stalkSpecializes_stalkMap, Category.assoc]

/-- Pullback of an actual scheme automorphism on a stalk at a fixed point. -/
def fixedStalkIso (e : X ≅ X) (x : X) (hx : e.hom x = x) :
    X.presheaf.stalk x ≅ X.presheaf.stalk x :=
  stalkIsoAtImage e x x hx

/-- The same morphism acts compatibly at the two endpoints of a specialization. -/
theorem fixedStalkIso_specializes (e : X ≅ X) (x y : X) (hx : e.hom x = x) (hy : e.hom y = y)
    (h : x ⤳ y) :
    X.presheaf.stalkSpecializes h ≫ (fixedStalkIso e x hx).hom =
      (fixedStalkIso e y hy).hom ≫ X.presheaf.stalkSpecializes h := by
  exact stalkIsoAtImage_specializes e x y x y hx hy h h

end WP.AlgebraicGeometry.MarkedCurves
