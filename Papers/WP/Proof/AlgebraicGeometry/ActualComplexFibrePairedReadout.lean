import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibrePair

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


def packed (a : Model e → Model d) (b : Model e → ℂ) (z : Model e) :=
  paired h (a z,b z)

def packedReal (a : Model e → Model d) (b : Model e → ℂ) :=
  (complexify e).symm ∘ packed h a b ∘ complexify e

theorem packed_apply (a : Model e → Model d) (b : Model e → ℂ) (z : RealModel e) :
    packedReal h a b z = coordinates h ((complexify d).symm (a (complexify e z)),
      axisR.symm (b (complexify e z))) := by
  apply (complexify e).injective
  rw [← paired_coordinates,ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply]
  exact (complexify e).apply_symm_apply _

theorem packed_deriv {a : Model e → Model d} {b : Model e → ℂ} {z : RealModel e}
    (ha : AnalyticAt ℂ a (complexify e z)) (hb : AnalyticAt ℂ b (complexify e z)) :
    DifferentiableAt ℝ (packedReal h a b) z ∧ 0 ≤ (fderiv ℝ (packedReal h a b) z).det := by
  have he : AnalyticAt ℂ (packed h a b) (complexify e z) :=
    ((paired h).analyticAt _).comp (ha.prod hb)
  exact ⟨(complexify e).symm.differentiableAt.comp z
    ((he.differentiableAt.restrictScalars ℝ).comp z (complexify e).differentiableAt),
    determinant_complex he⟩

end FibrePatch

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
