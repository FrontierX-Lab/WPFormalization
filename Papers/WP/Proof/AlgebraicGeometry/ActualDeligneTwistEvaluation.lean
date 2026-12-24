import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFreshPole

/-! Reading the canonical pole inclusion on any two nested opens. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open Opposite
open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.BaseChange
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace Divisor

variable {X A B D : Scheme.{0}} {I M : X.Modules}
    {σ : A ⟶ X} {τ : B ⟶ X} {δ : D ⟶ X}
    [IsClosedImmersion σ] [IsClosedImmersion τ] [IsClosedImmersion δ]

def introduce (i : I ⟶ unit X) (M : X.Modules) : M ⟶ homSheaf X I M :=
  (homUnitIso X M).inv ≫ mapHom X (unit X) M i (𝟙 _)

theorem introduce_app (i : I ⟶ unit X) (U : X.Opens)
    (a : Γ(M, U)) (V : (Over U)ᵒᵖ) (b : Γ(I, V.unop.left)) :
    ((introduce i M).app U a).val.app V b =
      (show Γ(X,V.unop.left) from i.app V.unop.left b) • M.presheaf.map V.unop.hom.op a := by
  let t := (unitSectionLinearEquiv X M U).symm a
  let r : Γ(X,V.unop.left) := i.app V.unop.left b
  have he : t.val.app V (1 : Γ(X,V.unop.left)) = M.presheaf.map V.unop.hom.op a := by
    have ht := unitSectionEquiv_restrict X M V.unop.hom.le t
    have he : unitSectionEquiv X M U t = a := (unitSectionLinearEquiv X M U).apply_symm_apply a
    rw [he] at ht
    exact ht
  change t.val.app V r = r • M.presheaf.map V.unop.hom.op a
  have hm := (t.val.app V).hom.map_smul r (1 : Γ(X,V.unop.left))
  change t.val.app V (r * (1 : Γ(X,V.unop.left))) = r • t.val.app V (1 : Γ(X,V.unop.left)) at hm
  rw [mul_one, he] at hm
  exact hm

end Divisor

end WP.AlgebraicGeometry.MarkedCurves.Deligne
