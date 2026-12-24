import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreVerticalJacobian

/-! The last coordinate consists of the final adjacent pair of real coordinates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MeasureTheory Filter WP.Geometry.Cohomology
open scoped ENNReal NNReal Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
open WP.External.TopPairing Pieces

namespace FibrePatch
open Forget

variable {g n r k d e M N : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family r k}
    {P : Pieces Y d} {Q : Pieces Z e} {R : P.Pairs} {S : Q.Pairs}
    {F : LocalMap (realDiagram S) (realDiagram R)}
    {U : FiniteCover P N} {V : FiniteCover Q M}
    {D : Subdivision e M N} {h : e = d + 1}



variable (h : e = d + 1)


def axisR : RealModel 1 ≃L[ℝ] ℂ :=
  (complexify 1).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℂ)

theorem axisR_values (x : RealModel 1) : axisR x = complexify 1 x 0 := rfl

def paired (_h : e = d + 1) : Model d × ℂ →L[ℂ] Model e :=
  ContinuousLinearMap.pi fun i => if hi : i.val < d then
    (ContinuousLinearMap.proj (R := ℂ) (⟨i.val,hi⟩ : Fin d)).comp
      (ContinuousLinearMap.fst ℂ (Model d) ℂ)
    else ContinuousLinearMap.snd ℂ (Model d) ℂ

theorem paired_coordinates (x : RealModel d) (w : RealModel 1) :
    paired h (complexify d x,axisR w) = complexify e (coordinates h (x,w)) := by
  funext i
  by_cases hi : i.val < d
  · let a : Fin d := ⟨i.val,hi⟩
    have he : paired h (complexify d x,axisR w) i = complexify d x a := by
      simp [paired,hi,a]
    rw [he,complexify_apply,complexify_apply]
    rw [← coordinates_left h x w,← coordinates_left h x w]
    rfl
  have he : paired h (complexify d x,axisR w) i = axisR w := by
    simp [paired,hi]
  rw [he,axisR_values,complexify_one,complexify_apply]
  rw [← coordinates_right h x w 0,← coordinates_right h x w 1]
  have ha : location h (.inr 0) = ⟨2 * i.val,by omega⟩ := Fin.ext (by
    change 2 * d + 0 = 2 * i.val
    omega)
  have hb : location h (.inr 1) = ⟨2 * i.val + 1,by omega⟩ := Fin.ext (by
    change 2 * d + 1 = 2 * i.val + 1
    omega)
  rw [ha,hb]

end FibrePatch

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
