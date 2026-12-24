import Papers.WP.Proof.AlgebraicGeometry.ActualClutchNoncollisionOpen

/-! The differential at a retained marking is invertible unless it collides with the image point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract

open WP.Geometry.Prestable StableMarkedFamilyOver

local notation:max "pt " R:max => Spec (CommRingCat.of R)
local notation "M" => StableMarkedFamilyOver (pt ℂ)

variable {S T X Y U V : Scheme.{0}} {g n : ℕ}


open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.SectionConormal.BaseChange

local notation "P" => Scheme.Modules.pullback

theorem nonzero {K : Type} [Field K]
    (A : M g (n + 1)) [IsAffine A.base] [IsReduced A.base] (hr : 2 < 2 * g + n)
    (i : Fin n) (x : pt K ⟶ A.base)
    (hx : x ≫ A.family.prestable.marks 0 ≫ ((@system g n g n hr).obj A).c ≠
      x ≫ ((@system g n g n hr).obj A).old.prestable.marks i) :
    let D := (@system g n g n hr).obj A
    IsIso ((P x).map (conormalMap (D.old.prestable.marks i)
      (A.family.prestable.marks i.succ) D.c (𝟙 _)
      ((D.marks i).trans (Category.id_comp _).symm))) := by
  intro D
  let _ := chart_reduced D.old
  exact D.nonzero (system_away g n g n hr A) i x hx

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract
