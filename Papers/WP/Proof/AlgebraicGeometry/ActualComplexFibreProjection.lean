import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreSubdivision

/-! Horizontal projection and derivatives in the product coordinates. -/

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

variable {d e : ℕ} (h : e = d + 1)

def projection : RealModel e →L[ℝ] RealModel d :=
  let a : Fin (2 * d) ⊕ Fin (2 * 1) ≃ Fin (2 * e) :=
    finSumFinEquiv.trans (finCongr (by omega))
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (a (Sum.inl i))

theorem projection_coordinates (z : RealModel d × RealModel 1) :
    projection h (coordinates h z) = z.1 := by
  let a : Fin (2 * d) ⊕ Fin (2 * 1) ≃ Fin (2 * e) :=
    finSumFinEquiv.trans (finCongr (by omega))
  let E := (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin (2 * d) ⊕ Fin (2 * 1) => ℝ))
  funext i
  exact MeasurableEquiv.piCongrLeft_apply_apply a (β := fun _ => ℝ) (E.symm z) (Sum.inl i)

theorem projection_derivative {x : RealModel e} (P : Patch e)
    (hx : P.dom ∈ 𝓝 x) (f : RealModel e → RealModel d) (g : RealModel d → RealModel d)
    (hf : DifferentiableAt ℝ f (P.fn x)) (hg : DifferentiableAt ℝ g (f (P.fn x)))
    (he : (fun z => g (f (P.fn z))) =ᶠ[𝓝 x] projection h) :
    ((fderiv ℝ g (f (P.fn x))).comp (fderiv ℝ f (P.fn x))).comp (P.deriv x) =
      projection h := by
  have hp := (P.differentiable x (mem_of_mem_nhds hx)).hasFDerivAt hx
  have hu := (hg.hasFDerivAt.comp (P.fn x) hf.hasFDerivAt).comp x hp
  exact hu.unique ((projection h).hasFDerivAt.congr_of_eventuallyEq he)

end FibrePatch

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
