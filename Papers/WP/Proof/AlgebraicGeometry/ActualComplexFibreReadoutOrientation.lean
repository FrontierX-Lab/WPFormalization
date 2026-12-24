import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibrePairedReadout

/-! A holomorphic base map and vertical readout preserve orientation on product patches. -/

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


theorem readout_orientation {x : RealModel d} {w : RealModel 1}
    (B : Patch e) (hw : coordinates h (x, w) ∈ B.dom)
    (ho : 0 < (B.deriv (coordinates h (x, w))).det)
    (hn : B.dom ∈ 𝓝 (coordinates h (x, w)))
    {a : Model e → Model d} {b : Model e → ℂ}
    (ha : AnalyticAt ℂ a (complexify e (B.fn (coordinates h (x, w)))))
    (hb : AnalyticAt ℂ b (complexify e (B.fn (coordinates h (x, w)))))
    (he : (fun z => (complexify d).symm (a (complexify e (B.fn z)))) =ᶠ[𝓝 (coordinates h (x, w))]
      projection h) :
    let r := fun t => axisR.symm (b (complexify e (B.fn (coordinates h (x, t)))))
    DifferentiableAt ℝ r w ∧ 0 ≤ (fderiv ℝ r w).det := by
  let z := coordinates h (x, w)
  let f := packedReal h a b
  let L := (fderiv ℝ f (B.fn z)).comp (B.deriv z)
  obtain ⟨hf,hp⟩ := packed_deriv h ha hb
  have hd : HasFDerivAt (f ∘ B.fn) L z :=
    hf.hasFDerivAt.comp z ((B.differentiable z hw).hasFDerivAt hn)
  have hL : (projection h).comp L = projection h := by
    apply ((projection h).hasFDerivAt.comp z hd).unique
    apply (projection h).hasFDerivAt.congr_of_eventuallyEq
    filter_upwards [he] with t ht
    simp only [Function.comp_apply,f,packed_apply,projection_coordinates]
    exact ht
  have hr := (lastPair h).hasFDerivAt.comp w (hd.comp w (coordinates_deriv h x w))
  have ht : (lastPair h) ∘ (f ∘ B.fn) ∘ (fun t => coordinates h (x, t)) =
      (fun t => axisR.symm (b (complexify e (B.fn (coordinates h (x, t)))))) := by
    funext t
    simp only [Function.comp_apply,f,packed_apply,lastPair_coordinates]
  rw [ht] at hr
  refine ⟨hr.differentiableAt,?_⟩
  rw [hr.fderiv,vertical_jacobian h L hL]
  change 0 ≤ LinearMap.det ((fderiv ℝ f (B.fn z)).toLinearMap.comp (B.deriv z).toLinearMap)
  rw [LinearMap.det_comp]
  exact mul_nonneg hp ho.le

end FibrePatch

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
